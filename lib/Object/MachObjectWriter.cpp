//===- MachObjectWriter.cpp - The Mach-O file of a module for arm64 -------===//
#include "Object/MachObjectWriter.h"
#include <algorithm>

namespace lamvil {
namespace {
// Names and numbers of <mach-o/loader.h>, <mach-o/nlist.h>, <mach-o/arm64/reloc.h> and
// <mach-o/compact_unwind_encoding.h>.
enum : uint32_t {
  MH_MAGIC_64 = 0xfeedfacf,
  CPU_TYPE_ARM64 = 0x0100000c,
  MH_OBJECT = 1,
  MH_SUBSECTIONS_VIA_SYMBOLS = 0x2000,
  LC_SYMTAB = 2,
  LC_DYSYMTAB = 0xb,
  LC_SEGMENT_64 = 0x19,
  LC_BUILD_VERSION = 0x32,
  PLATFORM_MACOS = 1,

  S_REGULAR = 0,
  S_ZEROFILL = 1,
  S_CSTRING_LITERALS = 2,
  S_4BYTE_LITERALS = 3,
  S_8BYTE_LITERALS = 4,
  S_MOD_INIT_FUNC_POINTERS = 9,
  S_16BYTE_LITERALS = 0xe,
  S_THREAD_LOCAL_REGULAR = 0x11,
  S_THREAD_LOCAL_ZEROFILL = 0x12,
  S_THREAD_LOCAL_VARIABLES = 0x13,
  S_ATTR_DEBUG = 0x02000000,
  S_ATTR_TEXT = 0x80000400, // S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS

  UNWIND_ARM64_FRAME_X19_X20_PAIR = 0x00000001,
  UNWIND_ARM64_FRAME_D8_D9_PAIR = 0x00000100,
  UNWIND_ARM64_MODE_FRAMELESS = 0x02000000,
  UNWIND_ARM64_MODE_FRAME = 0x04000000,
  UNWIND_HAS_LSDA = 0x40000000,
};
enum : uint8_t { N_EXT = 1, N_SECT = 0xe, N_PEXT = 0x10 };
enum : uint16_t { N_NO_DEAD_STRIP = 0x20, N_WEAK_REF = 0x40, N_WEAK_DEF = 0x80, N_ALT_ENTRY = 0x200 };
enum : uint32_t {
  ARM64_RELOC_UNSIGNED,
  ARM64_RELOC_SUBTRACTOR,
  ARM64_RELOC_BRANCH26,
  ARM64_RELOC_PAGE21,
  ARM64_RELOC_PAGEOFF12,
  ARM64_RELOC_GOT_LOAD_PAGE21,
  ARM64_RELOC_GOT_LOAD_PAGEOFF12,
  ARM64_RELOC_POINTER_TO_GOT,
  ARM64_RELOC_TLVP_LOAD_PAGE21,
  ARM64_RELOC_TLVP_LOAD_PAGEOFF12,
  ARM64_RELOC_ADDEND,
};
} // namespace

bool MachObjectWriter::Section::isZero() const {
  const uint32_t type = flags & 0xff;
  return type == S_ZEROFILL || type == S_THREAD_LOCAL_ZEROFILL;
}

// Starts an object and returns its offset.
uint64_t MachObjectWriter::Section::begin(unsigned log2_align) {
  align = std::max(align, log2_align);
  if (isZero())
    return zero_size = (zero_size + (uint64_t(1) << log2_align) - 1) & -(uint64_t(1) << log2_align);
  content.align(1u << log2_align);
  return content.size();
}

uint32_t MachObjectWriter::getSection(std::string_view segment, std::string_view name, uint32_t flags) {
  for (uint32_t i = 0; i != sections.size(); ++i)
    if (sections[i].name == name && sections[i].segment == segment)
      return i;
  Section &s = sections.emplace_back();
  s.segment = segment, s.name = name, s.flags = flags;
  return sections.size() - 1;
}

// `name`: the segment and the section, as in the attribute.
uint32_t MachObjectWriter::customSection(std::string_view name, bool is_text) {
  const size_t comma = name.find(',');
  const std::string_view segment = name.substr(0, comma), rest = comma == name.npos ? "" : name.substr(comma + 1);
  if (segment.empty() || segment.size() > 16 || rest.empty() || rest.size() > 16 || rest.find(',') != rest.npos)
    error = "section '" + std::string(name) + "'";
  return getSection(segment, rest, is_text ? S_ATTR_TEXT : S_REGULAR);
}

MachObjectWriter::Symbol &MachObjectWriter::symbol(uint32_t n) {
  while (symbols.size() < m.symbols.size())
    symbols.push({});
  return symbols[n];
}

uint32_t MachObjectWriter::addLocal(std::string name, uint32_t section, uint64_t value) {
  locals.push_back({std::move(name), section, value});
  return first_local_symbol + locals.size() - 1;
}

void MachObjectWriter::addJumpTables(const Definition &d, const FunctionCode &code) {
  const uint32_t n = getSection("__TEXT", "__const", S_REGULAR);
  for (const MJumpTable &t : code.jump_tables) {
    const uint64_t begin = section(n).begin(2);
    section(n).content.fill(4 * t.num_blocks);
    const uint32_t table = addLocal("l_jump_table" + std::to_string(num_jump_tables++), n, begin);
    for (uint32_t i = 0; i != t.num_blocks; ++i) {
      section(n).relocate(begin + 4 * i, table, 0, Reloc::Subtrahend);
      section(n).relocate(begin + 4 * i, d.symbol, code.table_targets[t.first + i], Reloc::Abs32);
    }
  }
}

void MachObjectWriter::addFunction(const Definition &d, const Func &f, FunctionCode &code) {
  OwnedVec<uint32_t> constant_symbols;
  for (const MConstant &c : code.constants)
    constant_symbols.push(constantSymbol(c));
  const uint32_t first_table = first_local_symbol + locals.size();
  if (!code.jump_tables.empty())
    addJumpTables(d, code);
  const uint32_t n = d.section.empty() ? getSection("__TEXT", "__text", S_ATTR_TEXT) : customSection(d.section, true);
  Section &s = section(n);
  const uint64_t offset = s.begin(std::max<unsigned>(d.align, 2));
  s.content.append(code.bytes.begin(), code.bytes.size());
  // Two functions have two addresses.
  if (code.bytes.empty())
    s.content.u32(0);
  for (const Fixup &x : code.fixups)
    s.relocate(offset + x.offset,
               x.symbol >= first_table_symbol      ? first_table + (x.symbol - first_table_symbol)
               : x.symbol >= first_constant_symbol ? constant_symbols[x.symbol - first_constant_symbol]
                                                   : x.symbol,
               x.addend, x.type);
  symbol(d.symbol) = {.section = n, .value = offset, .is_retained = d.is_retained};

  const FunctionInfo &info = m.functions[d.function];
  debug.addFunction(info, d.symbol, 0, f, code);
  if (!info.has_unwind_table && code.pads.empty())
    return;
  uint32_t table = 0;
  if (!code.pads.empty()) {
    const uint32_t tables = getSection("__TEXT", "__gcc_except_tab", S_REGULAR);
    const uint64_t begin = section(tables).begin(2);
    writeExceptionTable(code, section(tables).content, [&](uint32_t at, uint32_t i) {
      section(tables).relocate(at, code.catch_types[i], 0, Reloc::GotPC32);
    });
    table = addLocal("GCC_except_table" + std::to_string(num_exception_tables++), tables, begin);
  }
  // The unwinder finds the saved registers by the frame pointer, or the caller by
  // the size of the frame.
  constexpr uint8_t dwarf_x19 = 19, dwarf_x29 = 29, dwarf_d8 = 72;
  uint32_t encoding = 0, frame_size = 0;
  bool has_frame = false;
  for (const CodeEvent &x : code.events) {
    if (x.kind == CodeEvent::DefCfaOffset)
      frame_size = std::max(frame_size, uint32_t(x.value));
    has_frame |= (x.kind == CodeEvent::DefCfa || x.kind == CodeEvent::DefCfaRegister) && x.reg == dwarf_x29;
    if (x.kind == CodeEvent::Offset && x.reg >= dwarf_x19 && x.reg < dwarf_x29)
      encoding |= UNWIND_ARM64_FRAME_X19_X20_PAIR << (x.reg - dwarf_x19) / 2;
    else if (x.kind == CodeEvent::Offset && x.reg >= dwarf_d8)
      encoding |= UNWIND_ARM64_FRAME_D8_D9_PAIR << (x.reg - dwarf_d8) / 2;
  }
  encoding |=
      has_frame ? UNWIND_ARM64_MODE_FRAME : UNWIND_ARM64_MODE_FRAMELESS | std::min(frame_size / 16, 0xfffu) << 12;
  Section &unwind = section(getSection("__LD", "__compact_unwind", S_ATTR_DEBUG));
  const uint64_t begin = unwind.begin(3);
  unwind.content.u64(0);
  unwind.content.u32(std::max(code.bytes.size(), 4u));
  unwind.content.u32(encoding | (table ? UNWIND_HAS_LSDA : 0));
  unwind.content.u64(0);
  unwind.content.u64(0);
  unwind.relocate(begin, d.symbol, 0, Reloc::Abs64);
  if (table) {
    unwind.relocate(begin + 16, info.personality - 1, 0, Reloc::Abs64);
    unwind.relocate(begin + 24, table, 0, Reloc::Abs64);
  }
}

uint32_t MachObjectWriter::dataSection(const Definition &d) {
  const Linkage linkage = m.symbols[d.symbol].linkage;
  const bool is_weak = linkage == Linkage::Weak, is_zero = isBSS(d);
  if (!d.section.empty())
    return customSection(d.section, false);
  // The dynamic linker writes constants with addresses.
  if (d.is_constant && d.num_relocs)
    return getSection("__DATA", "__const", S_REGULAR);
  if (!d.is_constant)
    return is_zero && !is_weak ? getSection("__DATA", "__bss", S_ZEROFILL) : getSection("__DATA", "__data", S_REGULAR);
  // The linker takes sections with literals apart by their contents.
  if (d.is_mergeable && !is_weak && d.data) {
    if (d.char_size == 1)
      return getSection("__TEXT", "__cstring", S_CSTRING_LITERALS);
    if (!d.char_size && d.size == 4 && d.align <= 2)
      return getSection("__TEXT", "__literal4", S_4BYTE_LITERALS);
    if (!d.char_size && d.size == 8 && d.align <= 3)
      return getSection("__TEXT", "__literal8", S_8BYTE_LITERALS);
    if (!d.char_size && d.size == 16 && d.align <= 4)
      return getSection("__TEXT", "__literal16", S_16BYTE_LITERALS);
  }
  return getSection("__TEXT", "__const", S_REGULAR);
}

// Returns the offset.
uint64_t MachObjectWriter::addData(uint32_t n, const Definition &d) {
  Section &s = section(n);
  const uint64_t offset = s.begin(d.align);
  // Two objects have two addresses.
  const uint64_t size = std::max<uint64_t>(d.size, 1);
  if (s.isZero())
    s.zero_size += size;
  else if (d.data && d.size)
    s.content.append(d.data, d.size);
  else
    s.content.fill(size);
  for (const DataReloc &r : m.data_relocs.slice(d.first_reloc, d.num_relocs))
    s.relocate(offset + r.offset, r.symbol, r.addend, Reloc::Abs64);
  return offset;
}

void MachObjectWriter::addVariable(const Definition &d) {
  if (m.symbols[d.symbol].linkage == Linkage::Common) {
    symbol(d.symbol) = {.section = common, .value = std::max<uint64_t>(d.size, 1), .align = d.align};
    return;
  }
  if (m.symbols[d.symbol].tls == TLSModel::None) {
    const uint32_t n = dataSection(d);
    symbol(d.symbol) = {.section = n, .value = addData(n, d), .is_retained = d.is_retained};
    return;
  }
  // The symbol is that of a descriptor, which refers to the initial value.
  const uint32_t values = isBSS(d) ? getSection("__DATA", "__thread_bss", S_THREAD_LOCAL_ZEROFILL)
                                   : getSection("__DATA", "__thread_data", S_THREAD_LOCAL_REGULAR);
  const uint32_t value = addLocal(nameOf(d.symbol) + "$tlv$init", values, addData(values, d));
  const uint32_t n = getSection("__DATA", "__thread_vars", S_THREAD_LOCAL_VARIABLES);
  Section &s = section(n);
  const uint64_t offset = s.begin(3);
  s.content.fill(24);
  if (!tlv_bootstrap)
    tlv_bootstrap = addLocal("__tlv_bootstrap", undefined, 0);
  s.relocate(offset, tlv_bootstrap, 0, Reloc::Abs64);
  s.relocate(offset + 16, value, 0, Reloc::Abs64);
  symbol(d.symbol) = {.section = n, .value = offset, .is_retained = d.is_retained};
}

void MachObjectWriter::addAlias(const Definition &d) {
  const DataReloc &r = m.data_relocs[d.first_reloc];
  const Symbol target = symbol(r.symbol);
  if (d.kind == Definition::IFunc)
    error = "ifunc";
  else if (target.section >= common)
    error = "alias of something that is not defined";
  else
    symbol(d.symbol) = {.section = target.section, .value = target.value + r.addend, .is_alternative = r.addend != 0};
}

// The constants that code refers to by address.
void MachObjectWriter::addConstants() {
  OwnedVec<bool> is_used;
  is_used.assign(m.symbols.size(), false);
  for (const Section &s : sections)
    for (const Fixup &x : s.relocs)
      if (x.symbol < is_used.size())
        is_used[x.symbol] = true;
  for (uint32_t i = 0; i != m.symbols.size(); ++i) {
    const SymbolInfo &s = m.symbols[i];
    if (!is_used[i] || !s.name.empty() || !s.data)
      continue;
    Definition d{};
    d.kind = Definition::Variable;
    d.symbol = i;
    d.is_constant = d.is_mergeable = true;
    d.align = s.align, d.size = s.size, d.data = s.data;
    d.first_reloc = s.first_reloc, d.num_relocs = s.num_relocs;
    addVariable(d);
    m.editSymbol(i).linkage = Linkage::Private;
  }
}

void MachObjectWriter::addStructors() {
  OwnedVec<Structor> sorted;
  for (const Structor &x : m.structors)
    sorted.push(x);
  std::stable_sort(sorted.begin(), sorted.end(),
                   [](const Structor &a, const Structor &b) { return a.priority < b.priority; });
  for (const Structor &x : sorted) {
    assert(!x.is_destructor);
    Section &s = section(getSection("__DATA", "__mod_init_func", S_MOD_INIT_FUNC_POINTERS));
    const uint64_t offset = s.begin(3);
    s.content.u64(0);
    s.relocate(offset, x.symbol, 0, Reloc::Abs64);
  }
}

void MachObjectWriter::addDebugSections() {
  debug.write();
  for (uint32_t i = 0; i != DebugWriter::num_sections; ++i) {
    DebugWriter::Section &from = debug.sections[i];
    if (!from.content.size())
      continue;
    Section &s = section(getSection("__DWARF", "__debug_" + std::string(debug.nameOf(i)), S_ATTR_DEBUG));
    s.content = std::move(from.content);
    // The linker does not merge these sections, so an offset in one is a number.
    for (const Fixup &x : from.relocs)
      if (x.type == Reloc::Abs32)
        s.content.set32(x.offset, x.addend);
      else
        s.relocs.push(x);
  }
}

// The linker removes names that begin with l.
std::string MachObjectWriter::nameOf(uint32_t n) const {
  if (n >= first_local_symbol)
    return locals[n - first_local_symbol].name;
  const std::string_view name = m.symbols[n].name;
  if (name.empty())
    return "l_const." + std::to_string(n);
  if (name[0] == '\1')
    return std::string(name.substr(1));
  return (m.symbols[n].linkage == Linkage::Private ? "l_" : "_") + std::string(name);
}

ByteWriter MachObjectWriter::finish(std::string &message) {
  if (!m.assembler.empty())
    message = "assembler outside of functions";
  getSection("__TEXT", "__text", S_ATTR_TEXT);
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Variable)
      addVariable(d);
  addStructors();
  addConstants();
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Alias || d.kind == Definition::IFunc)
      addAlias(d);
  addDebugSections();
  if (!error.empty()) {
    message = error;
    return {};
  }
  return write();
}

ByteWriter MachObjectWriter::write() {
  while (symbols.size() < m.symbols.size())
    symbols.push({});
  // Sections without bytes are the last.
  OwnedVec<uint32_t> order;
  for (bool is_zero : {false, true})
    for (uint32_t i = 0; i != sections.size(); ++i)
      if (sections[i].isZero() == is_zero)
        order.push(i);
  uint64_t address = 0, file_size = 0;
  for (uint32_t i = 0; i != order.size(); ++i) {
    Section &s = sections[order[i]];
    address = (address + (uint64_t(1) << s.align) - 1) & -(uint64_t(1) << s.align);
    s.address = address, s.number = i + 1;
    address += s.isZero() ? s.zero_size : s.content.size();
    if (!s.isZero())
      file_size = address;
  }

  // Local symbols, then definitions for other files, then undefined ones.
  OwnedVec<uint32_t> numbers, local_numbers;
  numbers.assign(symbols.size(), ~0u);
  local_numbers.assign(locals.size(), ~0u);
  OwnedVec<bool> is_used;
  is_used.assign(symbols.size(), false);
  for (const Section &s : sections)
    for (const Fixup &x : s.relocs)
      if (x.symbol < first_local_symbol)
        is_used[x.symbol] = true;
  for (uint32_t n : m.required_symbols)
    is_used[n] = true;
  ByteWriter symtab, strings;
  strings.u8(0);
  uint32_t num_symbols = 0;
  auto add_symbol = [&](const std::string &name, uint8_t type, uint32_t section, uint16_t desc, uint64_t value) {
    symtab.u32(strings.size());
    strings.string(name);
    symtab.u8(type), symtab.u8(section), symtab.u16(desc), symtab.u64(value);
    return num_symbols++;
  };
  auto is_local = [&](uint32_t i) {
    return m.symbols[i].linkage == Linkage::Internal || m.symbols[i].linkage == Linkage::Private;
  };
  auto add_definitions = [&](bool wants_local) {
    for (uint32_t i = 0; i != symbols.size(); ++i) {
      const Symbol &s = symbols[i];
      if (s.section >= common || is_local(i) != wants_local)
        continue;
      const SymbolInfo &info = m.symbols[i];
      const uint8_t type =
          N_SECT | (wants_local ? 0 : N_EXT) | (!wants_local && info.visibility == Visibility::Hidden ? N_PEXT : 0);
      const uint16_t desc = (info.linkage == Linkage::Weak ? N_WEAK_DEF : 0) | (s.is_retained ? N_NO_DEAD_STRIP : 0) |
                            (s.is_alternative ? N_ALT_ENTRY : 0);
      const Section &in = sections[s.section];
      numbers[i] = add_symbol(nameOf(i), type, in.number, desc, in.address + s.value);
    }
  };
  for (uint32_t i = 0; i != locals.size(); ++i) {
    if (locals[i].section == undefined)
      continue;
    const Section &in = sections[locals[i].section];
    local_numbers[i] = add_symbol(locals[i].name, N_SECT, in.number, 0, in.address + locals[i].value);
  }
  add_definitions(/*wants_local=*/true);
  const uint32_t num_local = num_symbols;
  add_definitions(/*wants_local=*/false);
  const uint32_t num_defined = num_symbols - num_local;
  for (uint32_t i = 0; i != symbols.size(); ++i) {
    const Symbol &s = symbols[i];
    if (s.section == common)
      numbers[i] = add_symbol(nameOf(i), N_EXT, 0, s.align << 8, s.value);
    else if (s.section == undefined && is_used[i])
      numbers[i] = add_symbol(nameOf(i), N_EXT, 0, m.symbols[i].linkage == Linkage::UndefinedWeak ? N_WEAK_REF : 0, 0);
  }
  if (tlv_bootstrap)
    local_numbers[tlv_bootstrap - first_local_symbol] =
        add_symbol(locals[tlv_bootstrap - first_local_symbol].name, N_EXT, 0, 0, 0);

  // In the place of an addend that a relocation does not have is that of ADDEND, or for UNSIGNED, the data.
  ByteWriter relocs;
  OwnedVec<uint32_t> first_reloc, num_relocs;
  auto add_reloc = [&](uint32_t offset, uint32_t symbol, bool is_relative, unsigned log2_size, bool is_extern,
                       uint32_t type) {
    relocs.u32(offset);
    relocs.u32(symbol | is_relative << 24 | log2_size << 25 | is_extern << 27 | type << 28);
  };
  for (uint32_t i : order) {
    Section &s = sections[i];
    const uint32_t first = relocs.size() / 8;
    for (const Fixup &x : s.relocs) {
      const uint32_t number =
          x.symbol >= first_local_symbol ? local_numbers[x.symbol - first_local_symbol] : numbers[x.symbol];
      // LLDB reads these sections from the object file and does not apply relocations.
      if (s.segment == "__DWARF" && symbols[x.symbol].section < common) {
        const Section &to = sections[symbols[x.symbol].section];
        const uint64_t address = to.address + symbols[x.symbol].value + x.addend;
        memcpy(&s.content.bytes[x.offset], &address, 8);
        add_reloc(x.offset, to.number, false, 3, /*is_extern=*/false, ARM64_RELOC_UNSIGNED);
        continue;
      }
      if (x.type == Reloc::Abs64) {
        memcpy(&s.content.bytes[x.offset], &x.addend, 8);
        add_reloc(x.offset, number, false, 3, true, ARM64_RELOC_UNSIGNED);
        continue;
      }
      if (x.type == Reloc::Subtrahend || x.type == Reloc::Abs32) {
        memcpy(&s.content.bytes[x.offset], &x.addend, 4);
        add_reloc(x.offset, number, false, 2, true,
                  x.type == Reloc::Abs32 ? ARM64_RELOC_UNSIGNED : ARM64_RELOC_SUBTRACTOR);
        continue;
      }
      if (x.addend)
        add_reloc(x.offset, uint32_t(x.addend) & 0xffffff, false, 2, false, ARM64_RELOC_ADDEND);
      static constexpr struct {
        uint8_t type;
        bool is_relative;
      } kinds[] = {
          {ARM64_RELOC_BRANCH26, true},
          {ARM64_RELOC_PAGE21, true},
          {ARM64_RELOC_PAGEOFF12, false},
          {ARM64_RELOC_GOT_LOAD_PAGE21, true},
          {ARM64_RELOC_GOT_LOAD_PAGEOFF12, false},
          {ARM64_RELOC_TLVP_LOAD_PAGE21, true},
          {ARM64_RELOC_TLVP_LOAD_PAGEOFF12, false},
          {ARM64_RELOC_POINTER_TO_GOT, true},
      };
      static_assert(std::size(kinds) == unsigned(Reloc::Subtrahend) - unsigned(Reloc::Branch26));
      const auto &kind = kinds[unsigned(x.type) - unsigned(Reloc::Branch26)];
      add_reloc(x.offset, number, kind.is_relative, 2, true, kind.type);
    }
    first_reloc.push(first), num_relocs.push(relocs.size() / 8 - first);
  }

  const uint32_t segment_size = 72 + 80 * sections.size(), commands_size = segment_size + 24 + 24 + 80;
  const uint32_t contents = (32 + commands_size + 15) & -16;
  const uint32_t relocs_at = contents + ((file_size + 7) & -8), symtab_at = relocs_at + relocs.size(),
                 strings_at = symtab_at + symtab.size();
  strings.align(8);
  ByteWriter out;
  auto add_name = [&](std::string_view name) {
    out.append(name.data(), name.size());
    out.fill(16 - name.size());
  };
  for (uint32_t v : std::initializer_list<uint32_t>{MH_MAGIC_64, CPU_TYPE_ARM64, 0u, MH_OBJECT, 4u, commands_size,
                                                    MH_SUBSECTIONS_VIA_SYMBOLS, 0u})
    out.u32(v);
  out.u32(LC_SEGMENT_64), out.u32(segment_size);
  add_name("");
  for (uint64_t v : {uint64_t(0), address, uint64_t(contents), file_size})
    out.u64(v);
  for (uint32_t v : {7u, 7u, uint32_t(sections.size()), 0u}) // readable, writable and executable
    out.u32(v);
  for (uint32_t i = 0; i != order.size(); ++i) {
    const Section &s = sections[order[i]];
    add_name(s.name), add_name(s.segment);
    out.u64(s.address), out.u64(s.isZero() ? s.zero_size : s.content.size());
    out.u32(s.isZero() ? 0 : contents + s.address), out.u32(s.align);
    out.u32(num_relocs[i] ? relocs_at + 8 * first_reloc[i] : 0), out.u32(num_relocs[i]);
    out.u32(s.flags);
    out.fill(12);
  }
  for (uint32_t v : std::initializer_list<uint32_t>{LC_BUILD_VERSION, 24u, PLATFORM_MACOS,
                                                    uint32_t(m.target.macos_version) << 8, 0u, 0u})
    out.u32(v);
  for (uint32_t v : std::initializer_list<uint32_t>{LC_SYMTAB, 24u, symtab_at, num_symbols, strings_at, strings.size()})
    out.u32(v);
  for (uint32_t v : std::initializer_list<uint32_t>{LC_DYSYMTAB, 80u, 0u, num_local, num_local, num_defined,
                                                    num_local + num_defined, num_symbols - num_local - num_defined})
    out.u32(v);
  out.fill(48);
  for (uint32_t i : order) {
    const Section &s = sections[i];
    if (s.isZero())
      continue;
    out.fill(contents + s.address - out.size());
    out.append(s.content.bytes.begin(), s.content.size());
  }
  out.fill(relocs_at - out.size());
  for (const ByteWriter *w : {&relocs, &symtab, &strings})
    out.append(w->bytes.begin(), w->size());
  return out;
}
} // namespace lamvil

//===- ElfObjectWriter.cpp - The ELF file of a module for x86-64 ----------===//
#include "Object/ElfObjectWriter.h"
#include "Target/X86/X86Assembler.h"
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace lamvil;

ElfObjectWriter::ElfObjectWriter(ModuleInfo &m, const ObjectOptions &options) : ObjectWriter(m, options) {
  syncSymbols();
}

// Gives the symbols and groups that are new in the module the same index in the file.
void ElfObjectWriter::syncSymbols() {
  while (groups.size() < m.comdats.size())
    groups.push(~0u);
  for (uint32_t i = elf.symbols.size(); i < m.symbols.size(); ++i) {
    const SymbolInfo &s = m.symbols[i];
    ElfWriter::Symbol e;
    switch (s.linkage) {
    case Linkage::Private:
      e.is_private = true;
      [[fallthrough]];
    case Linkage::Internal:
      e.binding = STB_LOCAL;
      break;
    case Linkage::Weak:
    case Linkage::UndefinedWeak:
      e.binding = STB_WEAK;
      break;
    default:
      break;
    }
    e.is_bound_locally = s.is_bound_locally;
    e.visibility = uint8_t(s.visibility);
    if (s.tls != TLSModel::None)
      e.type = STT_TLS;
    elf.symbols.push(e);
  }
}

uint32_t ElfObjectWriter::groupOf(uint32_t comdat) {
  if (comdat == ~0u)
    return ~0u;
  uint32_t &group = groups[comdat];
  if (group == ~0u) {
    const Comdat &c = m.comdats[comdat];
    ElfWriter::Symbol &symbol = elf.symbols[c.symbol];
    if (!symbol.name)
      symbol.name = elf.addString(m.symbols[c.symbol].name);
    group = elf.addGroup(c.symbol, !c.is_group_only);
  }
  return group;
}

uint32_t ElfObjectWriter::addDefinition(const Definition &d, uint32_t section, uint64_t offset, uint64_t size) {
  ElfWriter::Symbol &s = elf.symbols[d.symbol];
  if (!s.name)
    s.name = elf.addString(m.symbols[d.symbol].name);
  s.section = section, s.value = offset, s.size = size;
  if (s.type != STT_TLS)
    s.type = d.kind == Definition::Function ? STT_FUNC : d.kind == Definition::IFunc ? STT_GNU_IFUNC : STT_OBJECT;
  return section;
}

uint32_t ElfObjectWriter::textSection(const Definition &d) {
  constexpr uint64_t flags = SHF_ALLOC | SHF_EXECINSTR;
  uint64_t retain = d.is_retained ? SHF_GNU_RETAIN : 0;
  uint32_t group = groupOf(d.comdat);
  if (!d.section.empty())
    return elf.getSection(d.section, SHT_PROGBITS, flags | retain, 0, group);
  if (group != ~0u || options.function_sections || retain)
    return elf.addSection(".text", m.symbols[d.symbol].name, SHT_PROGBITS, flags | retain, 0, group,
                          &elf.symbols[d.symbol].name);
  return elf.getSection(".text", SHT_PROGBITS, flags);
}

uint32_t ElfObjectWriter::addJumpTables(const Definition &d, const FunctionCode &code, uint32_t text, uint64_t offset,
                                        OwnedVec<uint64_t> &places) {
  uint32_t group = groupOf(d.comdat);
  uint32_t n = group != ~0u || options.function_sections
                   ? elf.addSection(".rodata", m.symbols[d.symbol].name, SHT_PROGBITS, SHF_ALLOC, 0, group)
                   : elf.getSection(".rodata", SHT_PROGBITS, SHF_ALLOC);
  const bool is_absolute = m.target.has_fixed_addresses;
  for (const MJumpTable &t : code.jump_tables) {
    uint64_t begin = section(n).begin(2);
    places.push(begin);
    section(n).content.fill(4 * t.num_blocks);
    // The target's jumpToTable() reads the entries: absolute without PIC, otherwise relative to the table.
    for (uint32_t i = 0; i != t.num_blocks; ++i)
      section(n).relocate(begin + 4 * i, ElfWriter::first_section_symbol + text,
                          offset + code.table_targets[t.first + i] + (is_absolute ? 0 : 4 * i),
                          !is_absolute                  ? Reloc::PC32
                          : m.target.has_high_addresses ? Reloc::Abs32S
                                                        : Reloc::Abs32);
  }
  return n;
}

void ElfObjectWriter::addPatchableEntry(uint32_t text, uint64_t offset, uint32_t group) {
  uint32_t n = text < entry_sections.size() ? entry_sections[text] : ~0u;
  if (n == ~0u) {
    n = elf.addSection("__patchable_function_entries", "", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE | SHF_LINK_ORDER, 0,
                       group);
    section(n).linked_to = text;
    while (entry_sections.size() != elf.sections.size())
      entry_sections.push(~0u);
    entry_sections[text] = n;
  }
  const uint64_t at = section(n).begin(3);
  section(n).content.fill(8);
  section(n).relocate(at, ElfWriter::first_section_symbol + text, offset, Reloc::Abs64);
}

void ElfObjectWriter::addFunction(const Definition &d, const Func &f, FunctionCode &code) {
  OwnedVec<uint32_t> constant_symbols;
  for (const MConstant &c : code.constants)
    constant_symbols.push(constantSymbol(c));
  syncSymbols();
  uint32_t n = textSection(d);
  Section &s = section(n);
  unsigned size_align = std::bit_width(code.bytes.size() - 1);
  s.begin(d.align);
  unsigned align = std::max<unsigned>(d.align, std::countr_zero(code.align));
  uint64_t offset = s.begin(std::max(align, std::min<unsigned>(size_align, d.preferred_align)));
  if (m.num_entry_nops) {
    static constexpr uint8_t nop = 0x90;
    for (unsigned i = 0; i != m.num_entry_nops; ++i)
      s.content.append(&nop, 1);
    addPatchableEntry(n, offset, groupOf(d.comdat));
    offset += m.num_entry_nops;
  }
  section(n).content.append(code.bytes.begin(), code.bytes.size());
  OwnedVec<uint64_t> tables;
  uint32_t table_section = code.jump_tables.empty() ? 0 : addJumpTables(d, code, n, offset, tables);
  // What assembly defines is known at the end.
  Assembly a{.section = n, .offset = offset};
  for (const Fixup &x : code.fixups) {
    uint32_t symbol = x.symbol;
    if (symbol >= first_asm_label) {
      a.fixups.push(x);
      continue;
    }
    int64_t addend = x.addend;
    if (symbol >= first_table_symbol)
      addend += tables[symbol - first_table_symbol], symbol = ElfWriter::first_section_symbol + table_section;
    else if (symbol >= first_constant_symbol)
      symbol = constant_symbols[symbol - first_constant_symbol];
    section(n).relocate(offset + x.offset, symbol, addend, x.type);
  }
  if (!code.extras.empty() || !a.fixups.empty()) {
    a.extras = std::move(code.extras);
    assembly.push_back(std::move(a));
  }
  addDefinition(d, n, offset, code.bytes.size());
  const FunctionInfo &info = m.functions[d.function];
  if (!code.pads.empty()) {
    Place table = addExceptionTable(d, code);
    addFrame(info, n, offset, code, &table);
  } else if (info.has_unwind_table || m.has_debug_frame) {
    addFrame(info, n, offset, code, nullptr);
  }
  debug.addFunction(info, ElfWriter::first_section_symbol + n, offset, f, code);
}

static bool hasPrefix(std::string_view name, std::string_view prefix) {
  return name == prefix || (name.starts_with(prefix) && name[prefix.size()] == '.');
}

static uint32_t sectionType(std::string_view name) {
  return name.starts_with(".note")           ? SHT_NOTE
         : hasPrefix(name, ".init_array")    ? SHT_INIT_ARRAY
         : hasPrefix(name, ".fini_array")    ? SHT_FINI_ARRAY
         : hasPrefix(name, ".preinit_array") ? SHT_PREINIT_ARRAY
                                             : SHT_PROGBITS;
}

uint32_t ElfObjectWriter::dataSection(const Definition &d) {
  bool is_zero = !d.data && !d.num_relocs && !d.is_constant, is_tls = m.symbols[d.symbol].tls != TLSModel::None;
  // With PIC, the dynamic linker writes constants with addresses.
  bool is_writable = !d.is_constant || (d.num_relocs && !m.target.has_fixed_addresses) || is_tls;
  uint64_t flags =
      SHF_ALLOC | (is_writable ? SHF_WRITE : 0) | (is_tls ? SHF_TLS : 0) | (d.is_retained ? SHF_GNU_RETAIN : 0);
  uint32_t group = groupOf(d.comdat);
  if (!d.section.empty()) {
    bool is_bss = hasPrefix(d.section, ".bss") || hasPrefix(d.section, ".tbss");
    return elf.getSection(d.section, is_zero && is_bss ? uint32_t(SHT_NOBITS) : sectionType(d.section), flags, 0,
                          group);
  }
  std::string name;
  uint32_t entry_size = 0;
  is_zero = isBSS(d) && (is_tls || !d.is_constant);
  if (is_tls) {
    name = is_zero ? ".tbss" : ".tdata";
  } else if (is_zero) {
    name = ".bss";
  } else if (is_writable) {
    name = d.is_constant ? ".data.rel.ro" : ".data";
  } else {
    name = ".rodata";
    if (d.is_mergeable && d.char_size) {
      entry_size = d.char_size;
      flags |= SHF_MERGE | SHF_STRINGS;
      name += ".str" + std::to_string(entry_size) + "." + std::to_string(1u << d.align);
    } else if (d.is_mergeable && !d.num_relocs && d.size >= 4 && d.size <= 32 && std::has_single_bit(d.size)) {
      entry_size = d.size;
      flags |= SHF_MERGE;
      name += ".cst" + std::to_string(entry_size);
    }
  }
  uint32_t type = is_zero ? SHT_NOBITS : SHT_PROGBITS;
  if (group != ~0u || options.data_sections || d.is_retained)
    return elf.addSection(name, m.symbols[d.symbol].name, type, flags, entry_size, group, &elf.symbols[d.symbol].name);
  return elf.getSection(name, type, flags, entry_size);
}

void ElfObjectWriter::addDataRelocs(uint32_t n, uint64_t offset, std::span<const DataReloc> relocs) {
  for (const DataReloc &r : relocs)
    section(n).relocate(offset + r.offset, r.symbol, r.addend, Reloc::Abs64);
}

void ElfObjectWriter::addVariable(const Definition &d) {
  if (m.symbols[d.symbol].linkage == Linkage::Common) {
    addDefinition(d, ElfWriter::common, uint64_t(1) << d.align, std::max<uint64_t>(d.size, 1));
    return;
  }
  uint32_t n = dataSection(d);
  Section &s = section(n);
  uint64_t offset = s.begin(d.align);
  if (s.type == SHT_NOBITS)
    s.nobits_size += d.size;
  else if (d.data)
    s.content.append(d.data, d.size);
  else
    s.content.fill(d.size);
  addDefinition(d, n, offset, d.size);
  addDataRelocs(n, offset, m.data_relocs.slice(d.first_reloc, d.num_relocs));
}

void ElfObjectWriter::addAlias(const Definition &d, std::string &error) {
  const DataReloc &r = m.data_relocs[d.first_reloc];
  const ElfWriter::Symbol target = elf.symbols[r.symbol];
  if (target.section == ElfWriter::undefined || target.section == ElfWriter::common) {
    error = "alias of something that is not defined";
    return;
  }
  addDefinition(d, target.section, target.value + r.addend, d.size ? d.size : target.size);
  if (d.kind == Definition::Alias)
    elf.symbols[d.symbol].type = target.type;
}

// The constants that code refers to by address.
void ElfObjectWriter::addConstants() {
  OwnedVec<bool> is_used;
  is_used.assign(m.symbols.size(), false);
  for (const Section &s : elf.sections)
    for (const Fixup &x : s.relocs)
      if (x.symbol < is_used.size())
        is_used[x.symbol] = true;
  for (uint32_t i = 0; i != m.symbols.size(); ++i) {
    const SymbolInfo &s = m.symbols[i];
    if (!is_used[i] || !s.name.empty() || (!s.data && !s.num_addresses))
      continue;
    Definition d{};
    d.kind = Definition::Variable;
    d.symbol = i;
    d.is_constant = true;
    d.is_mergeable = !s.num_addresses;
    d.align = s.align, d.size = s.size, d.data = s.data;
    d.first_reloc = s.first_reloc, d.num_relocs = s.num_relocs;
    addVariable(d);
    // The distance from an entry is that from the table + 4 * j.
    for (uint32_t j = 0; j != s.num_addresses; ++j)
      if (const auto &a = m.relative_addresses[s.first_address + j]; a.symbol != ~0u)
        section(elf.symbols[i].section).relocate(elf.symbols[i].value + 4 * j, a.symbol, a.offset + 4 * j, Reloc::PC32);
    elf.symbols[i].binding = STB_LOCAL;
    elf.symbols[i].is_private = true;
    elf.symbols[i].name = elf.addString(".Lconst" + std::to_string(i));
  }
}

void ElfObjectWriter::addStructors() {
  constexpr uint32_t default_priority = 65535;
  OwnedVec<Structor> sorted;
  for (const Structor &x : m.structors)
    sorted.push(x);
  std::stable_sort(sorted.begin(), sorted.end(),
                   [](const Structor &a, const Structor &b) { return a.priority < b.priority; });
  for (const Structor &x : sorted) {
    std::string name = x.is_destructor ? ".fini_array" : ".init_array";
    if (x.priority != default_priority)
      name += "." + std::to_string(x.priority);
    uint32_t n = elf.getSection(name, x.is_destructor ? SHT_FINI_ARRAY : SHT_INIT_ARRAY, SHF_ALLOC | SHF_WRITE, 0,
                                groupOf(x.comdat));
    uint64_t offset = section(n).begin(3);
    section(n).content.u64(0);
    section(n).relocate(offset, x.symbol, 0, Reloc::Abs64);
  }
}

void ElfObjectWriter::addDebugSections() {
  debug.write();
  uint32_t numbers[DebugWriter::num_sections];
  for (uint32_t i = 0; i != DebugWriter::num_sections; ++i)
    if (debug.sections[i].content.size()) {
      const bool is_strings = i == DebugWriter::LineStr;
      numbers[i] = elf.getSection(".debug_" + std::string(debug.nameOf(i)), SHT_PROGBITS,
                                  is_strings ? SHF_MERGE | SHF_STRINGS : 0, is_strings);
    }
  for (uint32_t i = 0; i != DebugWriter::num_sections; ++i)
    if (DebugWriter::Section &s = debug.sections[i]; s.content.size()) {
      for (Fixup &x : s.relocs)
        if (x.type == Reloc::Abs32)
          x.symbol = ElfWriter::first_section_symbol + numbers[x.symbol];
      section(numbers[i]).content = std::move(s.content);
      section(numbers[i]).relocs = std::move(s.relocs);
    }
}

// Adds the sections of all assembly, and changes symbols.
void ElfObjectWriter::addAssembly(std::string &error) {
  if (!m.assembler.empty()) {
    std::string text;
    for (std::string_view s : m.assembler)
      text.append(s) += '\n';
    X86Encoder code;
    if (const std::string reason = Assembler(m, code, text, /*is_file=*/true).run(); !reason.empty())
      error = "assembler outside of functions: " + reason;
    assembly.push_back({std::move(code.extras)});
  }
  if (assembly.empty() || !error.empty())
    return;
  // The printer knows only the code of functions, and distances in jump tables.
  if (options.is_text && std::ranges::any_of(assembly, [](const Assembly &a) {
        return !a.extras.sections.empty() || !a.extras.changes.empty();
      })) {
    error = "sections and labels of inline assembly with -S";
    return;
  }
  std::unordered_map<std::string, uint32_t> symbols;
  for (uint32_t i = 0; i != m.symbols.size(); ++i)
    symbols.try_emplace(std::string(m.symbols[i].name), i);
  // The operands of .globl and .weak. Without them, a label is local.
  std::unordered_set<uint32_t> declared(m.required_symbols.begin(), m.required_symbols.end());
  std::vector<uint32_t> defined, named;
  struct Alias {
    uint32_t symbol;
    Fixup target;
  };
  std::vector<Alias> aliases;
  struct Version {
    uint32_t symbol;
    std::string_view name;
  };
  std::vector<Version> versions;
  auto fail = [&](const std::string &what) {
    if (error.empty())
      error = "assembler: " + what;
  };

  for (Assembly &a : assembly) {
    AsmExtras &x = a.extras;
    OwnedVec<uint32_t> names;
    for (const std::string &name : x.names) {
      const auto [it, is_new] = symbols.try_emplace(name, elf.symbols.size());
      if (is_new)
        elf.symbols.push({});
      ElfWriter::Symbol &s = elf.symbols[it->second];
      if (!s.name)
        s.name = elf.addString(name);
      if (is_new && name.starts_with(".L"))
        s.binding = STB_LOCAL, s.is_private = true;
      names.push(it->second), named.push_back(it->second);
    }
    struct Part {
      uint32_t section;
      uint64_t offset;
    };
    std::vector<Part> parts;
    for (const AsmSection &s : x.sections) {
      const uint32_t type = s.type == SHT_PROGBITS ? sectionType(s.name) : s.type;
      const uint32_t n = elf.getSection(s.name, type, s.flags, s.entry_size);
      parts.push_back({n, section(n).begin(std::countr_zero(s.align))});
      section(n).content.append(s.content.begin(), s.content.size());
    }
    auto place_of = [&](Fixup f) {
      if (f.symbol >= first_asm_name)
        f.symbol = names[f.symbol - first_asm_name];
      else if (f.symbol >= first_asm_section)
        f.addend += parts[f.symbol - first_asm_section].offset,
            f.symbol = ElfWriter::first_section_symbol + parts[f.symbol - first_asm_section].section;
      else if (f.symbol >= first_asm_label)
        f.addend += a.offset + x.labels[f.symbol - first_asm_label],
            f.symbol = ElfWriter::first_section_symbol + a.section;
      return f;
    };
    auto relocate = [&](uint32_t n, uint64_t offset, std::span<const Fixup> fixups) {
      for (const Fixup &f : fixups) {
        const Fixup to = place_of(f);
        section(n).relocate(offset + f.offset, to.symbol, to.addend, f.type);
      }
    };
    relocate(a.section, a.offset, std::span(a.fixups.begin(), a.fixups.size()));
    for (size_t i = 0; i != parts.size(); ++i)
      relocate(parts[i].section, parts[i].offset, std::span(x.sections[i].fixups.begin(), x.sections[i].fixups.size()));

    for (const AsmSymbolChange &c : x.changes) {
      using Change = AsmSymbolChange;
      const Fixup target = place_of({0, c.target, c.value, Reloc::None});
      const uint32_t n = place_of({0, c.symbol, 0, Reloc::None}).symbol;
      ElfWriter::Symbol &s = elf.symbols[n];
      const bool is_defined = s.section != ElfWriter::undefined;
      auto define = [&] {
        const bool has_name = c.symbol >= first_asm_name;
        if (is_defined)
          fail("second definition of '" +
               (has_name ? x.names[c.symbol - first_asm_name] : std::string(m.symbols[c.symbol].name)) + "'");
        defined.push_back(n);
      };
      switch (c.kind) {
      case Change::Define:
        define();
        s.section = target.symbol - ElfWriter::first_section_symbol, s.value = target.addend;
        break;
      case Change::Set:
        define();
        aliases.push_back({n, target});
        break;
      case Change::Weak:
        // clang refuses the change of a strong definition.
        if (is_defined && s.binding != STB_WEAK)
          fail("directive '.weak'");
        declared.insert(n), s.is_required = true, s.binding = STB_WEAK;
        break;
      case Change::Local:
        // clang refuses it for other symbols than local ones of the source and labels.
        if (declared.contains(n) ||
            (is_defined && s.binding != STB_LOCAL && std::ranges::find(defined, n) == defined.end()))
          fail("directive '.local'");
        s.binding = STB_LOCAL;
        break;
      case Change::Global:
        declared.insert(n), s.is_required = true;
        if (s.binding == STB_LOCAL)
          s.binding = STB_GLOBAL, s.is_private = false;
        break;
      case Change::Hidden:
      case Change::Protected:
        s.visibility = c.kind == Change::Hidden ? STV_HIDDEN : STV_PROTECTED;
        break;
      case Change::Type:
        s.type = c.value;
        break;
      case Change::Size:
        s.size = c.value;
        break;
      case Change::Version:
        versions.push_back({n, c.text});
        break;
      }
    }
  }

  // .set NAME, SYMBOL+OFFSET gives a definition a second name.
  for (const Alias &a : aliases) {
    const bool is_place = a.target.symbol >= ElfWriter::first_section_symbol;
    const ElfWriter::Symbol to = is_place
                                     ? ElfWriter::Symbol{.section = a.target.symbol - ElfWriter::first_section_symbol}
                                     : elf.symbols[a.target.symbol];
    if (to.section >= ElfWriter::common)
      return fail("directive '.set' with a symbol that is not defined");
    ElfWriter::Symbol &s = elf.symbols[a.symbol];
    s.section = to.section, s.value = to.value + a.target.addend, s.size = to.size;
    if (s.type == STT_NOTYPE)
      s.type = to.type;
  }
  for (const uint32_t n : defined)
    if (elf.symbols[n].binding == STB_GLOBAL && !declared.contains(n))
      elf.symbols[n].binding = STB_LOCAL;
  for (const uint32_t n : named)
    if (elf.symbols[n].binding == STB_LOCAL && elf.symbols[n].section == ElfWriter::undefined)
      fail("local symbol without a definition");
  // .symver SYMBOL, NAME@VERSION gives a definition a second name, and an undefined symbol a new one.
  for (const Version &v : versions) {
    const size_t version = v.name.find('@');
    ElfWriter::Symbol s = elf.symbols[v.symbol];
    const bool is_undefined = s.section == ElfWriter::undefined;
    if (version == v.name.npos || v.name.find("@@@") != v.name.npos || s.section == ElfWriter::common ||
        (is_undefined && v.name.substr(version + 1).starts_with('@')))
      return fail("version '" + std::string(v.name) + "'");
    s.name = elf.addString(v.name);
    if (is_undefined)
      elf.symbols[v.symbol] = s;
    else
      elf.symbols.push(s);
  }
}

void ElfObjectWriter::complete(std::string &error) {
  syncSymbols();
  // An empty .text is what tools expect.
  elf.getSection(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR);
  section(0).align = std::max(section(0).align, 1u);
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Variable)
      addVariable(d);
  addStructors();
  addConstants();
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Alias || d.kind == Definition::IFunc)
      addAlias(d, error);
  if (eh_frame != ~0u)
    section(eh_frame).content.align(8);
  addDebugSections();
  addAssembly(error);
  if (!m.ident.empty()) {
    Section &s = section(elf.getSection(".comment", SHT_PROGBITS, SHF_MERGE | SHF_STRINGS, 1));
    s.content.u8(0);
    s.content.string(m.ident);
  }
  if (m.cf_protection) {
    Section &s = section(elf.getSection(".note.gnu.property", SHT_NOTE, SHF_ALLOC));
    s.align = 8;
    constexpr uint32_t NT_GNU_PROPERTY_TYPE_0 = 5, GNU_PROPERTY_X86_FEATURE_1_AND = 0xc0000002;
    for (const uint32_t x : {4u, 16u, NT_GNU_PROPERTY_TYPE_0})
      s.content.u32(x);
    s.content.string("GNU");
    for (const uint32_t x : {GNU_PROPERTY_X86_FEATURE_1_AND, 4u, uint32_t(m.cf_protection), 0u})
      s.content.u32(x);
  }
  elf.getSection(".note.GNU-stack", SHT_PROGBITS, 0);
  for (uint32_t n : m.required_symbols) {
    elf.symbols[n].is_required = true;
    if (!elf.symbols[n].name)
      elf.symbols[n].name = elf.addString(m.symbols[n].name);
  }
  for (Section &s : elf.sections)
    for (Fixup &x : s.relocs) {
      if (x.symbol < elf.symbols.size() && !elf.symbols[x.symbol].name)
        elf.symbols[x.symbol].name = elf.addString(m.symbols[x.symbol].name);
      if (!options.relaxes_got_loads && (x.type == Reloc::GOTPCRELX || x.type == Reloc::REX_GOTPCRELX))
        x.type = Reloc::GOTPCREL;
    }
}

ByteWriter ElfObjectWriter::finish(std::string &error) {
  complete(error);
  return elf.write(m.source_name.substr(m.source_name.rfind('/') + 1));
}

//===- Module.cpp - Symbols, variables and their contents -----------------===//
#include "Lower/Lower.h"

namespace lamvil::hir {
using Int = unsigned __int128;

bool isConstObject(QualType t) {
  while (t->isArray() && !t.isConst())
    t = t.element();
  return t.isConst();
}

// Whether nothing writes to it after the start of the program.
static bool isConstantStorage(const Variable &v) {
  QualType t = v.type;
  while (t->isArray())
    t = t.element();
  return isConstObject(v.type) && !v.has_dynamic_init &&
         !(t->isRecord() && (t->record->has_mutable_field ||
                             (!t->record->has_trivial_destructor && !v.has_constant_destruction)));
}

static const Variable *asVariable(const Entity *e) {
  return e && e->kind == DeclKind::Variable ? as<Variable>(e) : nullptr;
}

//===----------------------------------------------------------------------===//
// Symbols
//===----------------------------------------------------------------------===//

uint32_t Lowering::addSymbol(const Entity *e, GlobalKind kind) {
  entities.push_back(e);
  Global g;
  g.kind = kind;
  globals.push(g);
  return m.symbols.push({});
}

uint32_t Lowering::symbolOf(const Entity &e) {
  e.is_used = true;
  if (e.symbol)
    return e.symbol - 1;
  // register unsigned long sp asm("rsp"); has no address.
  if (e.kind == DeclKind::Variable && as<Variable>(e).storage == Storage::Register)
    fail("variable in a register");
  if (options.is_cxx)
    first_uses.push_back(&e);
  if (e.linkage == hir::Linkage::External || e.attrs.rare->is_weakref) {
    if (nameOf(e).starts_with("__builtin_"))
      fail("'" + std::string(nameOf(e)) + "'");
    // A builtin function can have two declarations; and only if all are weak, the symbol is.
    auto [it, is_new] = externals.try_emplace(nameOf(e));
    if (is_new) {
      it->second = addSymbol(&e, GlobalKind::Declaration);
      globals[it->second].name = arena.save(it->first);
    } else if (const Entity *&known = entities[it->second];
               known ? !known->is_defined && (e.is_defined || (known->attrs.weak && !e.attrs.weak))
                     : !e.attrs.rare->is_weakref) {
      known = &e;
    }
    e.symbol = it->second + 1;
    return it->second;
  }
  const uint32_t symbol = addSymbol(&e, GlobalKind::Declaration);
  e.symbol = symbol + 1;
  if (options.is_cxx)
    globals[symbol].name = arena.save(nameOf(e));
  if (e.linkage == hir::Linkage::None)
    pending_statics.push_back(as<Variable>(&e));
  return symbol;
}

uint32_t Lowering::librarySymbol(std::string_view name) {
  auto it = externals.find(name);
  if (it == externals.end()) {
    it = externals.emplace(arena.save(name), 0).first;
    const uint32_t symbol = it->second = addSymbol(nullptr, GlobalKind::Declaration);
    globals[symbol].name = it->first;
    globals[symbol].binding = Binding::Global;
    m.editSymbol(symbol).is_object = m.editSymbol(symbol).is_non_null = true;
    m.editSymbol(symbol).is_dso_local = !options.pic_level;
  }
  return it->second;
}

// A constant that has no name in the object file.
static void addPrivate(ModuleInfo &m, Global &g, uint32_t symbol, const uint8_t *bytes, uint64_t size, uint32_t align,
                       bool is_zero) {
  g.kind = GlobalKind::Variable;
  g.is_private = g.is_constant = g.can_merge = true;
  g.is_zero = is_zero;
  g.align = std::countr_zero(align);
  g.size = size;
  g.bytes = bytes;
  SymbolInfo &s = m.editSymbol(symbol);
  s.is_object = s.is_non_null = s.is_constant = s.is_dso_local = true;
  s.align = g.align;
  s.size = size;
}

uint8_t *Lowering::zeroBytes(uint64_t size) {
  uint8_t *bytes = static_cast<uint8_t *>(arena.allocate(size, 16));
  if (size)
    memset(bytes, 0, size);
  return bytes;
}

// Returns the number of the first.
uint32_t Lowering::addRelocs(std::span<const DataReloc> relocs) {
  const uint32_t first = m.data_relocs.size();
  for (const DataReloc &r : relocs)
    m.data_relocs.push(r);
  return first;
}

uint32_t Lowering::stringSymbol(const StringLiteral &s, uint32_t align) {
  align = std::max<uint32_t>(align, s.char_size);
  const uint32_t size = s.bytes.size(), new_symbol = m.symbols.size();
  const uint64_t hash = std::hash<std::string_view>()({reinterpret_cast<const char *>(s.bytes.data()), size});
  const uint32_t symbol = strings.findOrAdd(hash, new_symbol, [&](uint32_t i) {
    const Global &g = globals[i];
    return g.size == size && g.align == std::countr_zero(align) && std::equal(g.bytes, g.bytes + size, s.bytes.data());
  });
  if (symbol != new_symbol)
    return symbol;
  addSymbol(nullptr, GlobalKind::Variable);
  const uint8_t *bytes = arena.copy(std::span<const uint8_t>(s.bytes.data(), size)).data();
  const bool is_zero = std::all_of(s.bytes.begin(), s.bytes.end(), [](uint8_t c) { return !c; });
  addPrivate(m, globals[symbol], symbol, bytes, size, align, is_zero);
  globals[symbol].name = arena.save(".L.str." + std::to_string(symbol));
  defined_symbols.push(symbol);
  m.editSymbol(symbol).data = bytes;
  // The linker merges strings that end with their only 0.
  if (!is_zero && size) {
    uint32_t first_zero = 0;
    auto is_character_zero = [&](uint32_t at) {
      return std::all_of(&s.bytes[at], &s.bytes[at] + s.char_size, [](uint8_t c) { return !c; });
    };
    while (first_zero != size && !is_character_zero(first_zero))
      first_zero += s.char_size;
    if (first_zero + s.char_size == size)
      globals[symbol].char_size = s.char_size;
  }
  return symbol;
}

uint32_t Lowering::opaqueConstant(Int bits) {
  const uint64_t hash = uint64_t(bits) * 0xbf58476d1ce4e5b9 ^ uint64_t(bits >> 64);
  const uint32_t new_symbol = m.symbols.size(), symbol = opaque_constants.findOrAdd(hash, new_symbol, [&](uint32_t i) {
    return !memcmp(m.symbols[i].data, &bits, sizeof(bits));
  });
  if (symbol == new_symbol) {
    addSymbol(nullptr, GlobalKind::None);
    SymbolInfo &s = m.editSymbol(symbol);
    s.is_constant = s.is_dso_local = true;
    s.align = 4, s.size = 16;
    s.data = arena.copy(std::span<const uint8_t>(reinterpret_cast<const uint8_t *>(&bits), 16)).data();
  }
  return symbol;
}

uint32_t Lowering::typeInfoList(std::span<const QualType> types) {
  std::vector<DataReloc> relocs;
  for (uint32_t i = 0; i != types.size(); ++i)
    relocs.push_back({8 * i, typeInfoSymbol(types[i]), 0});
  const uint32_t symbol = addSymbol(nullptr, GlobalKind::None);
  m.editSymbol(symbol).first_reloc = addRelocs(relocs), m.editSymbol(symbol).num_relocs = relocs.size();
  return symbol;
}

//===----------------------------------------------------------------------===//
// Contents
//===----------------------------------------------------------------------===//

void Lowering::writeInteger(uint64_t at, Int v, unsigned size, Image &out) {
  memcpy(out.bytes + at, &v, size);
  out.is_zero &= !v;
}

// Before other contents: null pointers to data members, which are -1.
void Lowering::writeMemberPointers(QualType type, uint64_t at, Image &out) {
  if (options.is_cxx)
    forEachMemberPointer(type, at, [&](uint64_t place) { writeInteger(place, -1, 8, out); });
}

bool Lowering::writeImage(const Body &body, NodeId id, QualType type, uint64_t at, const Field *bit_field, Image &out) {
  const Node &n = body[id];
  if (n.type->isVoid())
    return false;
  switch (n.kind) {
  case NodeKind::InitList:
    if (n.extra & ZeroFirst)
      memset(out.bytes + at, 0, sizeOf(n.type));
    writeMemberPointers(n.type, at, out);
    for (const Init &i : body.initsOf(n))
      if (!writeImage(body, i.value, body[i.value].type, at + i.offset, i.bit_field, out))
        return false;
    return true;
  case NodeKind::String: {
    std::span<const uint8_t> bytes = body.strings[uint32_t(n.a)].bytes;
    if (bytes.empty())
      return true;
    memcpy(out.bytes + at, bytes.data(), bytes.size());
    out.is_zero &= std::all_of(bytes.begin(), bytes.end(), [](uint8_t c) { return !c; });
    return true;
  }
  case NodeKind::FullExpr:
    return writeImage(body, n.a, type, at, bit_field, out);
  case NodeKind::Fill:
    if (n.b != NodeId::None || !n.type->isArray())
      return false;
    for (uint64_t i = 0, size = sizeOf(n.type.element()); i != n.type->count; ++i)
      if (!writeImage(body, n.a, n.type.element(), at + i * size, nullptr, out))
        return false;
    return true;
  case NodeKind::MemberConstant: {
    const Decl *member = targetOf(const_cast<Decl *>(n.decl));
    const int64_t adjustment = int32_t(uint32_t(n.b));
    if (!isMethodPointer(n.type)) {
      writeInteger(at, member ? int64_t(memberClass(as<Field>(*member)).second) + adjustment : -1, 8, out);
      return true;
    }
    const auto *f = as<Function>(member);
    const auto words = methodWords(f, adjustment);
    writeInteger(at, words.first, 8, out);
    writeInteger(at + 8, words.second, 8, out);
    if (f && !f->is_virtual) {
      out.relocs.push_back({uint32_t(at), symbolOf(as<Entity>(*f)), 0});
      out.is_zero = false;
    }
    return true;
  }
  case NodeKind::VTableAddress: {
    const auto &r = as<Record>(*n.decl);
    writeInteger(at, 0, 8, out);
    const uint32_t slot = groupOf(r).addressPoint(vtablePointers(r)[uint32_t(n.a)].base);
    out.relocs.push_back({uint32_t(at), tableSymbol(r), 8 * int64_t(slot)});
    out.is_zero = false;
    return true;
  }
  case NodeKind::CompoundLiteral:
    return n.type->isAggregate() && writeImage(body, n.a, type, at, nullptr, out);
  case NodeKind::ToUnion:
    return writeImage(body, n.a, body[n.a].type, at, nullptr, out);
  case NodeKind::BitCast:
    return writeImage(body, n.a, body[n.a].type, at, nullptr, out);
  case NodeKind::Splat:
    for (uint64_t i = 0, size = sizeOf(n.type.element()); i != n.type->count; ++i)
      if (!writeImage(body, n.a, n.type.element(), at + i * size, nullptr, out))
        return false;
    return true;
  case NodeKind::Load:
    if (n.type->isAggregate() || n.type->isVector()) {
      const Node &object = body[n.a];
      if (object.is(NodeKind::CompoundLiteral))
        return writeImage(body, object.a, type, at, nullptr, out);
      if (object.is(NodeKind::DeclRef) && object.decl->kind == DeclKind::Variable)
        if (auto *v = as<Variable>(object.decl); v->init != NodeId::None && v->is_constexpr)
          return writeImage(*v->body, v->init, type, at, nullptr, out);
      if (uint64_t offset; !options.is_cxx)
        if (const Variable *v = constSource(body, n, offset); v && v->init != NodeId::None)
          return copyImage(*v, offset, sizeOf(n.type), at, out);
      return false;
    }
    break;
  default:
    break;
  }
  if (isInMemory(n.type) || n.type->isVector())
    return false;
  ConstantValue v;
  if (!Evaluator(body).evaluate(id, v))
    return false;
  if (bit_field) {
    if (v.kind != ConstantValue::Int)
      return false;
    const uint64_t begin = 8 * at + bit_field->bit_offset;
    for (uint32_t b = 0; b != bit_field->bit_width; ++b) {
      uint8_t &byte = out.bytes[(begin + b) / 8], mask = 1u << (begin + b) % 8;
      byte = v.bits >> b & 1 ? byte | mask : byte & ~mask;
      out.is_zero &= !(v.bits >> b & 1);
    }
    return true;
  }
  const unsigned size = n.type->kind == TypeKind::LongDouble ? 10 : sizeOf(n.type);
  if (n.type->kind == TypeKind::Float128)
    fail("type " + print(n.type, options.is_cxx));
  if (v.kind == ConstantValue::Complex) {
    const unsigned part = sizeOf(n.type.element()), used = n.type.element()->kind == TypeKind::LongDouble ? 10 : part;
    writeInteger(at, v.bits, used, out), writeInteger(at + part, v.imaginary, used, out);
    return true;
  }
  if (v.kind != ConstantValue::Address) {
    writeInteger(at, v.bits, size, out);
    return true;
  }
  if (!v.isBase()) {
    writeInteger(at, v.bits, size, out);
    return true;
  }
  if (v.decl && v.decl->kind == DeclKind::Label) {
    writeInteger(at, as<Label>(v.decl)->number - (v.minus ? v.minus->number : 0) + v.bits, size, out);
    return true;
  }
  if (size != 8)
    return false;
  writeInteger(at, 0, size, out);
  DataReloc reloc{uint32_t(at), ~0u, int64_t(v.bits)};
  if (v.literal != NodeId::None) {
    const Node &literal = body[v.literal];
    reloc.symbol = literal.is(NodeKind::String)       ? stringSymbol(body.strings[uint32_t(literal.a)])
                   : literal.is(NodeKind::TypeInfoOf) ? typeInfoSymbol(body[literal.b].type)
                                                      : symbolOf(*as<Variable>(literal.decl));
  } else {
    reloc.symbol = symbolOf(*as<Entity>(v.decl));
  }
  out.relocs.push_back(reloc);
  out.is_zero = false;
  return true;
}

bool Lowering::makeImage(const Body &body, NodeId n, QualType type, uint64_t size, Image &out) {
  // No bytes for what is only 0.
  if (n == NodeId::None || (body[n].is(NodeKind::InitList) && body.initsOf(body[n]).empty()))
    if (!options.is_cxx || !hasMemberPointer(type))
      return true;
  if (size > UINT32_MAX) {
    fail("size of a variable");
    return true;
  }
  out.bytes = zeroBytes(size);
  if (n == NodeId::None)
    writeMemberPointers(type, 0, out);
  else if (!writeImage(body, n, type, 0, nullptr, out))
    return false;
  std::sort(out.relocs.begin(), out.relocs.end(),
            [](const DataReloc &a, const DataReloc &b) { return a.offset < b.offset; });
  return true;
}

// Writes the `size` bytes at `offset` of the initial value of `v` to `at`.
bool Lowering::copyImage(const Variable &v, uint64_t offset, uint64_t size, uint64_t at, Image &out) {
  Image whole;
  if (!makeImage(*v.body, v.init, v.type, std::max(sizeOf(v.type), v.flexible_end()), whole))
    return false;
  if (!whole.bytes)
    return true;
  memcpy(out.bytes + at, whole.bytes + offset, size);
  const uint64_t end = offset + size;
  for (const DataReloc &r : whole.relocs) {
    if (r.offset + 8 <= offset || r.offset >= end)
      continue;
    // *(const struct S *)((const char *)&s + 4) can have a part of a pointer.
    if (r.offset < offset || r.offset + 8 > end)
      return false;
    out.relocs.push_back({uint32_t(r.offset - offset + at), r.symbol, r.addend});
  }
  out.is_zero &= whole.is_zero;
  return true;
}

uint32_t Lowering::constantSymbol(const Body &body, std::span<const Init> inits, QualType type, uint64_t size,
                                  uint32_t align, std::vector<Init> &rest) {
  Image image;
  image.bytes = zeroBytes(size);
  writeMemberPointers(type, 0, image);
  for (const Init &i : inits)
    if (!writeImage(body, i.value, body[i.value].type, i.offset, i.bit_field, image))
      rest.push_back(i);
  const uint32_t symbol = addSymbol(nullptr, GlobalKind::Variable);
  Global &g = globals[symbol];
  addPrivate(m, g, symbol, image.bytes, size, align, image.is_zero);
  g.name = arena.save(".L__const." + std::to_string(symbol));
  std::sort(image.relocs.begin(), image.relocs.end(),
            [](const DataReloc &a, const DataReloc &b) { return a.offset < b.offset; });
  g.first_reloc = addRelocs(image.relocs), g.num_relocs = image.relocs.size();
  defined_symbols.push(symbol);
  return symbol;
}

//===----------------------------------------------------------------------===//
// Variables
//===----------------------------------------------------------------------===//

uint32_t Lowering::variableAlign(const Variable &v) const {
  uint32_t align = std::max(isComplete(v.type) ? alignOf(v.type) : 1, v.attrs.align);
  // The psABI of x86-64 aligns arrays from 16 bytes on.
  if (!m.target.isAArch64() && v.type->isArray() && !v.attrs.align && sizeOf(v.type) >= 16)
    align = std::max(align, 16u);
  return align;
}

void Lowering::lowerVariable(const Variable &v, const Function *function) {
  if (!lowered.insert(&v).second)
    return;
  const uint32_t symbol = symbolOf(v);
  // On macOS other files expect the wrapper here.
  if (m.target.isMacOS() && v.thread_wrapper() && v.linkage == hir::Linkage::External)
    threadWrapperSymbol(v);
  Image image;
  const uint64_t size = std::max(sizeOf(v.type), v.flexible_end());
  if (!makeImage(v.body ? *v.body : empty_body, v.has_dynamic_init ? NodeId::None : v.init, v.type, size, image))
    fail("initializer that is not constant");
  if (size > UINT32_MAX)
    fail("size of a variable");
  Global &g = globals[symbol];
  if (g.kind != GlobalKind::Declaration)
    fail("definition with the same name as another one: '" + std::string(g.name) + "'");
  g.kind = GlobalKind::Variable;
  if (v.is_tentative && v.linkage == hir::Linkage::External && (options.common || v.attrs.common) &&
      !v.attrs.no_common && !v.attrs.weak && v.attrs.rare->section.empty() && v.tls == TLSKind::None)
    g.kind = GlobalKind::Common;
  g.size = size;
  g.align = std::countr_zero(variableAlign(v));
  g.is_constant = isConstantStorage(v);
  g.is_zero = image.is_zero;
  g.bytes = image.bytes;
  g.section = arena.save(v.attrs.rare->section);
  g.is_retained = v.attrs.retain;
  g.first_reloc = addRelocs(image.relocs), g.num_relocs = image.relocs.size();
  if (function && !options.is_cxx && v.attrs.rare->asm_name.empty())
    g.name = arena.save(std::string(nameOf(*function)) + "." + std::string(nameOf(v)));
  defined_symbols.push(symbol);
  if (debug)
    debug->addGlobal(v, function, symbol);
}

// Returns false if it is not known what it stands for.
bool Lowering::lowerAlias(const Entity &e, const TranslationUnit &unit) {
  for (const Entity *target : unit.definitions) {
    if (nameOf(*target) != e.attrs.rare->alias || target == &e)
      continue;
    const uint32_t symbol = symbolOf(e), target_symbol = symbolOf(*target);
    Global &g = globals[symbol];
    g.kind = GlobalKind::Alias;
    g.is_ifunc = e.attrs.rare->is_ifunc;
    g.first_reloc = m.data_relocs.push({0, target_symbol, 0}), g.num_relocs = 1;
    defined_symbols.push(symbol);
    return true;
  }
  return false;
}

bool Lowering::defineVariables(TranslationUnit &unit) {
  bool has_changed = false;
  for (const Entity *e : unit.definitions) {
    if (lowered.contains(e) || e->attrs.rare->is_weakref)
      continue;
    if (!e->attrs.rare->alias.empty()) {
      lowered.insert(e);
      if (!lowerAlias(*e, unit))
        fail("alias of something that is not defined");
      has_changed = true;
    } else if (const Variable *v = asVariable(e);
               v && ((v->linkage == hir::Linkage::External && !v->is_linkonce) || v->is_used || v->attrs.used ||
                     v->attrs.retain || v->is_init_emitted)) {
      lowerVariable(*v, nullptr);
      has_changed = true;
    }
  }
  while (!pending_statics.empty()) {
    const Variable *v = pending_statics.back();
    pending_statics.pop_back();
    lowerVariable(*v, v->function);
    has_changed = true;
  }
  return defineTables() || has_changed;
}

void forgetSlots(const Function &f, const Body &body) {
  for (Variable *p : f.params)
    p->slot = ~0u;
  if (f.this_param)
    f.this_param->slot = ~0u;
  for (const Node &n : body.nodes) {
    if (n.is(NodeKind::DeclRef) || n.is(NodeKind::CompoundLiteral) || n.is(NodeKind::Declare)) {
      if (n.decl->kind == DeclKind::Variable)
        as<Variable>(n.decl)->slot = ~0u;
    } else if (n.is(NodeKind::LabelStatement) || n.is(NodeKind::Goto)) {
      as<Label>(n.decl)->target = ~0u;
    }
  }
  for (const HandlerInfo &h : body.handlers)
    if (h.variable)
      h.variable->slot = ~0u;
}

// Constructors and destructors: the base variant, and more if others can call them.
void Lowering::defineStructor(const Function &f, const Body &body) {
  const bool is_strong = linkageOf(f) == DataLinkage::Strong;
  const uint32_t base = symbolOf(as<Entity>(f));
  defineBody(f, body, Variant::Base, base);
  if (hasTwoBodies(f)) {
    if (f.parent->is_abstract && f.function_kind == FunctionKind::Constructor)
      return;
    forgetSlots(f, body);
    defineBody(f, body, Variant::Complete, symbolOf(f, Variant::Complete));
  } else if (is_strong) {
    const uint32_t symbol = symbolOf(f, Variant::Complete);
    Global &g = globals[symbol];
    g.kind = GlobalKind::Alias;
    g.first_reloc = m.data_relocs.push({0, base, 0}), g.num_relocs = 1;
    defined_symbols.push(symbol);
  }
  // Other files expect it here.
  if (f.is_virtual && (is_strong || (f.instance && f.instance->is_explicit_instantiation)))
    symbolOf(f, Variant::Deleting);
}

void Lowering::define(const Function &f, const Body &body) {
  if (!unsupported.empty())
    return;
  if (isStructor(f))
    defineStructor(f, body);
  else
    defineBody(f, body, Variant::Complete, symbolOf(as<Entity>(f)));
  if (!f.is_virtual || !unsupported.empty())
    return;
  if (f.parent->key_function == &f)
    tableSymbol(*f.parent);
  // Other files expect the thunks here. Those with a variable number of arguments are made from the body.
  if (linkageOf(f) == DataLinkage::Strong || f.type->is_variadic)
    for (const VTableGroup &group = groupOf(*f.parent); const auto *list : {&group.slots, &group.derived_thunks})
      for (const VTableSlot &slot : *list)
        if (slot.kind == VTableSlot::Function && slot.function == &f && (slot.object || slot.result))
          thunkSymbol(f, slot.variant, slot.object, slot.result, &body);
}

void Lowering::defineBody(const Function &f, const Body &body, Variant variant, uint32_t symbol) {
  Global &g = globals[symbol];
  if (!f.is_available_externally) {
    if (g.kind != GlobalKind::Declaration)
      fail("definition with the same name as another one: '" + std::string(g.name) + "'");
    g.kind = GlobalKind::Function;
    defined_symbols.push(symbol);
  }
  g.is_retained = f.attrs.retain;
  g.section = arena.save(f.attrs.rare->section);
  g.align = std::max<unsigned>(f.attrs.align ? std::countr_zero(f.attrs.align) : 0, options.function_align);
  FunctionInfo info{};
  info.subprogram = subprogramOf(f, symbol, body);
  const DataLinkage linkage = linkageOf(f);
  // What only this file declares is not in others, unless they include it.
  info.is_local = linkage == DataLinkage::Internal ||
                  (options.is_cxx && linkage == DataLinkage::LinkOnce && !f.is_available_externally &&
                   !sources.isInHeader(f.first_loc ? f.first_loc : f.loc));
  info.always_inline = f.attrs.always_inline;
  info.no_inline = f.attrs.no_inline || f.attrs.weak || (options.no_inline && !info.always_inline);
  info.is_exact = linkage != DataLinkage::LinkOnce && !f.attrs.weak && !f.is_available_externally;
  info.inline_hint = f.has_inline_keyword;
  info.is_cold = f.attrs.cold;
  info.no_red_zone = options.no_red_zone, info.no_jump_tables = options.no_jump_tables;
  info.optimizes_size = info.no_vectorize = options.optimizes_size;
  info.has_unwind_table = options.unwind_tables;
  info.frame_pointer = options.frame_pointer;
  info.no_tail_calls = !options.tail_calls || f.attrs.rare->disable_tail_calls;
  info.stack_protector = f.attrs.no_stack_protector ? StackProtector::None : options.stack_protector;
  info.calls_fentry = options.calls_fentry && !f.attrs.no_instrument_function;
  info.x86_features = options.x86_features | f.attrs.x86_features;
  info.is_discardable =
      f.is_available_externally ||
      ((info.is_local || linkage == DataLinkage::LinkOnce) && !f.attrs.used && !f.attrs.is_constructor &&
       !f.attrs.is_destructor && !(f.instance && f.instance->is_explicit_instantiation));
  m.editSymbol(symbol).is_discardable = info.is_discardable;
  if (f.attrs.is_constructor)
    m.structors.push({symbol, f.attrs.rare->constructor_priority, ~0u, false});
  // What an initializer uses was found after it, but runs before.
  if (f.is_initializer) {
    first_initializer = std::min(first_initializer, m.structors.size() - 1);
    std::rotate(m.structors.begin() + first_initializer, m.structors.end() - 1, m.structors.end());
  }
  if (f.attrs.is_destructor && m.target.isMacOS()) {
    // dyld runs only constructors.
    const uint32_t registration = namedSymbol("__register_dtor." + std::string(f.name->name));
    exit_registrations.push({registration, f.attrs.rare->destructor_priority, ~0u, false});
    pending_helpers.push_back([this, &f, registration] {
      defineHelper(registration, f, [&](FunctionInfo &info, Func &out) { lowerExitRegistration(*this, f, info, out); });
      setLinkage(registration, DataLinkage::Internal);
    });
  } else if (f.attrs.is_destructor) {
    m.structors.push({symbol, f.attrs.rare->destructor_priority, ~0u, true});
  }
  CoroutineFrame frame;
  if (body.coroutine)
    defineCoroutine(f, body, symbol, frame);
  funcs.emplace_back().setArena(arena);
  lowerFunction(*this, f, body, variant, info, funcs.back(), body.coroutine ? &frame : nullptr);
  funcs.back().index = m.editSymbol(symbol).function = m.functions.push(info);
  if (debug)
    debug->finishFunction();
  while (!pending_statics.empty()) {
    const Variable *v = pending_statics.back();
    pending_statics.pop_back();
    lowerVariable(*v, v->function);
  }
}

//===----------------------------------------------------------------------===//
// Lines
//===----------------------------------------------------------------------===//

uint32_t Lowering::fileId(std::string_view path) {
  // Code that the source does not have, such as the function that runs initializers, belongs to the main file.
  if (path.empty())
    return 0;
  if (path.data() == last_path.data() && path.size() == last_path.size())
    return last_file;
  last_path = path;
  const std::string mapped = remapPath(options.debug_prefixes, path);
  path = mapped;
  const uint32_t new_id = m.files.size(), id = file_ids.findOrAdd(std::hash<std::string_view>()(path), new_id,
                                                                  [&](uint32_t i) { return m.files[i].name == path; });
  if (id == new_id)
    m.files.push({m.files[0].dir, arena.save(path), {}, false});
  return last_file = id;
}

void Lowering::describeSource(std::string_view path, std::string_view directory, const WrittenTypes &written,
                              uint32_t language) {
  const std::string name = remapPath(options.debug_prefixes, path);
  m.locations.push({});
  m.files.push({arena.save(remapPath(options.debug_prefixes, directory)), arena.save(name), {}, false});
  file_ids.findOrAdd(std::hash<std::string_view>()(name), 0, [](uint32_t) { return false; });
  m.unit = {"lamvil", 0, uint16_t(language), options.dwarf_version};
  m.debug_entries.push({.kind = DebugEntry::Unit});
  debug = std::make_unique<DebugInfo>(m, arena, written, options.is_cxx, [this](SourceLoc loc) {
    const PresumedLoc at = sources.presumed(loc);
    return std::pair(fileId(at.file), at.line);
  });
}

uint32_t Lowering::locationId(SourceLoc loc, uint32_t scope) {
  // The tokens of one macro expansion are one place, or the line table gets a row for each argument.
  loc = sources.shown(loc);
  const uint64_t key = uint64_t(scope) << 32 | loc;
  if (key == last_loc)
    return last_location;
  auto [it, is_new] = location_ids.try_emplace(key, m.locations.size());
  if (is_new) {
    const PresumedLoc p = sources.presumed(loc);
    m.locations.push({fileId(p.file), p.line, p.column, scope});
  }
  last_loc = key;
  return last_location = it->second;
}

uint32_t Lowering::subprogramOf(const Function &f, uint32_t symbol, const Body &body) {
  if (!debug)
    return ~0u;
  const PresumedLoc at = sources.presumed(f.loc), start = sources.presumed(f.body_loc);
  Subprogram p{};
  p.name = debug->functionName(f);
  if (p.name.empty())
    p.name = globals[symbol].name;
  if (options.is_cxx || !f.attrs.rare->asm_name.empty())
    p.linkage_name = globals[symbol].name;
  p.file = fileId(at.file), p.line = at.line, p.scope_line = start.line;
  p.is_external = linkageOf(f) != DataLinkage::Internal;
  p.entry = debug->addFunction(f, body, m.subprograms.size());
  return m.subprograms.push(p);
}

//===----------------------------------------------------------------------===//
// The whole file
//===----------------------------------------------------------------------===//

uint8_t Lowering::operandOfParameter(const Function &f, unsigned n) {
  ArgRegs regs{.convention = f.type->convention};
  const bool has_object = isMethod(f);
  const auto params = f.type.raw()->canonical->params;
  // A function with alloc_size returns a pointer, so no operand is for the result.
  if (n <= has_object || n - has_object > params.size())
    return 0;
  regs.num_gp -= has_object;
  unsigned operand = has_object;
  for (unsigned i = 0;; ++i) {
    if (params[i]->isRecord() && !params[i]->record->is_complete)
      return 0;
    const PassInfo p = classifyArgument(params[i], regs);
    if (i + 1 == n - has_object)
      return p.kind == PassInfo::Direct && operand < UINT8_MAX ? operand + 1 : 0;
    operand += p.kind == PassInfo::Parts ? p.num_parts : p.kind != PassInfo::Ignore;
  }
}

void Lowering::describe(uint32_t symbol, const Entity &e) {
  Global &g = globals[symbol];
  SymbolInfo &s = m.editSymbol(symbol);
  const Variable *v = asVariable(&e);
  const bool is_definition = g.kind != GlobalKind::Declaration;
  if (g.name.empty())
    g.name = arena.save(nameOf(e).empty() ? ".compoundliteral" : nameOf(e));
  const DataLinkage linkage = linkageOf(e);
  const bool is_external = linkage != DataLinkage::Internal,
             is_shared_copy = linkage == DataLinkage::LinkOnce && is_definition;
  const bool is_weak_reference = !is_definition && e.attrs.mayBeNull();
  g.binding = !is_external                                          ? Binding::Local
              : e.attrs.weak || is_weak_reference || is_shared_copy ? Binding::Weak
                                                                    : Binding::Global;
  if (is_shared_copy)
    g.comdat = comdatOf(symbol);
  if (is_external)
    g.visibility = visibilityOf(e, is_definition);
  g.is_tls = v && v->tls != TLSKind::None;

  s.is_object = g.kind != GlobalKind::Alias;
  s.is_non_null = !is_weak_reference;
  s.is_not_library =
      e.kind == DeclKind::Function && e.name && e.name->builtin && !static_cast<const Function &>(e).builtin;
  if (const uint8_t n = e.attrs.rare->alloc_size; n && e.kind == DeclKind::Function) {
    const Function &f = static_cast<const Function &>(e);
    const uint8_t count = e.attrs.rare->alloc_count;
    s.alloc_size = operandOfParameter(f, n);
    s.alloc_count = operandOfParameter(f, count);
    // Without the count, the size alone says too little.
    if (count && !s.alloc_count)
      s.alloc_size = 0;
  }
  if (v) {
    s.is_constant = isConstantStorage(*v);
    s.align = is_definition && g.kind != GlobalKind::Alias ? g.align
              : isComplete(v->type) ? std::countr_zero(std::max(alignOf(v->type), v->attrs.align))
                                    : 0;
    s.size = is_weak_reference || !isComplete(v->type) ? 0 : std::max(g.size, sizeOf(v->type));
  }
  const bool is_shared = options.pic_level && !options.is_pie;
  const bool is_direct =
      options.accesses_directly.value_or(!options.pic_level) && (!options.pic_level || (v && !g.is_tls));
  // Without a definition the address is 0, which is too far away from code in a PIE.
  s.is_dso_local = (is_direct && !is_shared && !is_weak_reference) || !is_external ||
                   (g.visibility != Visibility::Default && !is_weak_reference) ||
                   (is_definition && !is_shared && !isCoalesced(linkage));
  if (g.is_tls) {
    s.tls = is_shared || m.target.isMacOS() ? TLSModel::GeneralDynamic
            : s.is_dso_local                ? TLSModel::LocalExec
                                            : TLSModel::InitialExec;
    if (!is_definition && !is_shared && g.visibility == Visibility::Default)
      s.tls = TLSModel::InitialExec;
    s.tls = promisedModel(e, s.tls);
  }
}

void Lowering::finish(const TranslationUnit &unit) {
  for (const Structor &x : exit_registrations)
    m.structors.push(x);
  m.cf_protection = options.cf_protection, m.probes_stack = options.probes_stack;
  m.zeroed_registers = options.zeroed_registers;
  if (m.zeroed_registers != ZeroedRegisters::None && std::ranges::any_of(m.functions, [&](const FunctionInfo &f) {
        return m.abis[f.abi].convention != CallConv::Default;
      }))
    fail("-fzero-call-used-regs= with other calling conventions");
  m.no_sse = options.no_sse, m.no_x87 = options.no_x87, m.stack_align = options.stack_align;
  m.aligns_loops = options.aligns_loops;
  if (options.stack_protector != StackProtector::None) {
    m.stack_check_fail = librarySymbol("__stack_chk_fail");
    m.guard_segment = options.guard_segment;
    if (m.guard_segment == Segment::None)
      m.stack_guard = librarySymbol("__stack_chk_guard");
    else if (!options.stack_guard.empty())
      m.stack_guard = librarySymbol(options.stack_guard);
  }
  if (options.has_indirect_thunks)
    for (const char *r :
         {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"})
      m.indirect_thunks.push(librarySymbol(std::string("__x86_indirect_thunk_") + r));
  if (options.retpoline) {
    m.retpoline_thunk = librarySymbol("__llvm_retpoline_r11");
    globals[m.retpoline_thunk].binding = Binding::Weak, globals[m.retpoline_thunk].visibility = Visibility::Hidden;
    if (m.uses_preserve_none)
      fail("preserve_none, which has arguments in r11, with -mretpoline");
  }
  if (options.has_return_thunk)
    m.return_thunk = librarySymbol("__x86_return_thunk");
  if (options.calls_fentry)
    m.fentry = librarySymbol("__fentry__");
  m.has_debug_frame = options.has_debug_frame;
  m.hardens_returns = options.hardens_returns, m.hardens_jumps = options.hardens_jumps;
  m.pads_thunks = options.pads_thunks, m.num_entry_nops = options.num_entry_nops;
  for (std::string_view text : unit.assembler) {
    // ".globl name": libstdc++ requires a symbol this way.
    text.remove_prefix(std::min(text.find_first_not_of(" \t\n"), text.size()));
    text = text.substr(0, text.find_last_not_of(" \t\n") + 1);
    const size_t space = text.find(' ');
    const std::string_view directive = text.substr(0, space);
    if ((directive == ".globl" || directive == ".global") && text.find_first_of(" \t\n,;#\"", space + 1) == text.npos)
      m.required_symbols.push(librarySymbol(text.substr(space + 1)));
    else if (!text.empty())
      m.assembler.push(arena.save(text));
  }
  defineThreadWrappers();
  for (uint32_t s = 0; s != entities.size(); ++s)
    if (entities[s])
      describe(s, *entities[s]);
  // On macOS other files call the wrapper of a variable instead of having their own.
  if (m.target.isMacOS())
    for (const Variable *v : wrapped_variables)
      if (Global &g = globals[threadWrapperSymbol(*v)]; g.binding != Binding::Local)
        g.visibility = visibilityOf(*v, v->is_defined);
  for (uint32_t s = 0; s != globals.size(); ++s) {
    const Global &g = globals[s];
    SymbolInfo &info = m.editSymbol(s);
    if (g.kind == GlobalKind::None)
      continue;
    const bool is_weak = g.binding == Binding::Weak;
    info.name = g.name;
    info.visibility = g.visibility;
    info.linkage = g.is_private                   ? lamvil::Linkage::Private
                   : g.kind == GlobalKind::Common ? lamvil::Linkage::Common
                   : g.kind == GlobalKind::Declaration
                       ? is_weak ? lamvil::Linkage::UndefinedWeak : lamvil::Linkage::Undefined
                   : g.binding == Binding::Local ? lamvil::Linkage::Internal
                   : is_weak                     ? lamvil::Linkage::Weak
                                                 : lamvil::Linkage::External;
  }
  for (uint32_t s : defined_symbols)
    addDefinition(s);
  findUses();
  if (debug)
    debug->finish();
}

void Lowering::addDefinition(uint32_t symbol) {
  const Global &g = globals[symbol];
  const Entity *e = entities[symbol];
  SymbolInfo &s = m.editSymbol(symbol);
  Definition d{Definition::Variable, symbol};
  if (g.comdat)
    d.comdat = g.comdat - 1;
  d.section = g.section;
  d.align = g.align;
  d.is_retained = g.is_retained;
  d.first_reloc = g.first_reloc, d.num_relocs = g.num_relocs;
  if (g.kind == GlobalKind::Function) {
    d.kind = Definition::Function;
    d.function = s.function;
    // Pointers to members use bit 0 for virtual functions.
    if (e && isMethod(as<Function>(*e)))
      d.align = std::max<uint8_t>(d.align, 1);
    d.preferred_align = 4;
  } else if (g.kind == GlobalKind::Alias) {
    d.kind = g.is_ifunc ? Definition::IFunc : Definition::Alias;
    s.is_object = false;
    // Calls of a constructor name the alias.
    if (!g.is_ifunc && g.binding != Binding::Weak && g.num_relocs)
      s.function = m.symbols[m.data_relocs[g.first_reloc].symbol].function;
  } else {
    d.is_constant = g.is_constant, d.is_mergeable = g.can_merge;
    d.char_size = g.char_size;
    d.size = g.size;
    d.data = g.is_zero ? nullptr : g.bytes;
    if (d.section.empty() && d.size >= 32 && !g.is_private && e)
      d.align = std::max<uint8_t>(d.align, 4);
    // The copies of what is weak because it is in several files are equal.
    if (s.is_constant && !(e && e->attrs.weak))
      s.data = g.bytes, s.first_reloc = g.first_reloc, s.num_relocs = g.num_relocs;
    s.is_discardable = (s.linkage == lamvil::Linkage::Internal || s.linkage == lamvil::Linkage::Private) &&
                       !(e && (e->attrs.used || e->attrs.retain));
    s.is_uncaptured = s.linkage == lamvil::Linkage::Internal && e && s.is_discardable;
  }
  m.definitions.push(d);
}

namespace {
// What is done with an address, in the order of how little is known afterwards.
enum class AddressUse { Read, Written, Captured };
} // namespace

// How `u.user` uses its operand u.n, an address.
static AddressUse useOfAddress(const Func &f, const ModuleInfo &m, UseRef u) {
  using enum AddressUse;
  const Op &def = f[u.user];
  switch (def.opc) {
  case Opcode::Load:
    return def.flags & Volatile ? Written : Read;
  case Opcode::Store:
    return u.n == 1 ? Written : Captured;
  case Opcode::Call: {
    const Intrinsic k = m.calls[def.extra].kind;
    if (k == Intrinsic::Memset)
      return Written;
    return k != Intrinsic::Memcpy && k != Intrinsic::Memmove ? Captured
           : u.n == 1 && !f.constBits(f.operand(u.user, 3))  ? Read
                                                             : Written;
  }
  case Opcode::GEP: {
    AddressUse use = u.n ? Captured : Read;
    for (UseRef v : f.uses(u.user))
      if (use != Captured)
        use = std::max(use, useOfAddress(f, m, v));
    return use;
  }
  default:
    // Also a comparison: GVN replaces equal values.
    return Captured;
  }
}

// The calls whose callee is a function of the file; whether functions are used in another way, whether the address of a
// variable goes anywhere, and whether nothing writes to it.
void Lowering::findUses() {
  OwnedVec<bool> is_written;
  is_written.assign(m.symbols.size(), false);
  auto keep = [&](uint32_t symbol) {
    if (m.symbols[symbol].function != ~0u)
      m.functions[m.symbols[symbol].function].is_discardable = false;
  };
  for (const DataReloc &r : m.data_relocs)
    keep(r.symbol), m.editSymbol(r.symbol).is_uncaptured = false;
  for (Func &f : funcs) {
    for (uint32_t id = f.num_args; id != f.numOps(); ++id) {
      const OpId op = OpId(id);
      const Opcode opc = f[op].opc;
      if (isConstant(opc) || opc == Opcode::Dead)
        continue;
      const OperandRange operands = f.operands(op);
      const uint32_t callee = opc == Opcode::Call || opc == Opcode::Invoke ? calleeOf(f, m, op) : ~0u;
      if (callee != ~0u)
        f.addImportedCallee(callee);
      for (uint32_t i = 0; i != operands.size(); ++i) {
        const Op &v = f[operands[i]];
        if (v.opc != Opcode::ConstSymbol)
          continue;
        if (!isCall(opc))
          keep(v.extra);
        else if (const uint32_t function = m.symbols[v.extra].function; function != ~0u && i + 1 != operands.size())
          f.addImportedArgument(function);
        if (SymbolInfo &symbol = m.editSymbol(v.extra); symbol.is_uncaptured) {
          const AddressUse use = useOfAddress(f, m, {op, i});
          symbol.is_uncaptured = use != AddressUse::Captured;
          is_written[v.extra] |= use == AddressUse::Written;
        }
      }
    }
  }
  if (!options.opt_level)
    return;
  // Other means than the functions of the file can change what is in a section of its own, as in Linux.
  for (Definition &d : m.definitions) {
    SymbolInfo &s = m.editSymbol(d.symbol);
    if (!s.is_uncaptured || is_written[d.symbol] || !d.section.empty() || s.tls != TLSModel::None)
      continue;
    const Global &g = globals[d.symbol];
    s.is_constant = d.is_constant = true;
    s.data = g.bytes, s.first_reloc = g.first_reloc, s.num_relocs = g.num_relocs;
  }
}
} // namespace lamvil::hir

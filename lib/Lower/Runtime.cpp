//===- Runtime.cpp - What the C++ runtime library reads -------------------===//
// Virtual tables, descriptions of types, and functions that the source does not have. References to them are collected;
// at the end of the file it is known which of them this file defines.
#include "Lower/Lower.h"

using namespace lamvil;
using namespace lamvil::hir;
using HK = hir::TypeKind;

//===----------------------------------------------------------------------===//
// Names and who defines them
//===----------------------------------------------------------------------===//

std::string_view Lowering::nameOf(const Entity &e) {
  if (e.attrs.rare->is_weakref)
    return e.attrs.rare->alias;
  if (!e.attrs.rare->asm_name.empty())
    return e.attrs.rare->asm_name;
  if (!options.is_cxx)
    return e.name ? e.name->name : std::string_view();
  if (!e.name_number) {
    std::string_view name = ".temporary";
    if (e.kind == DeclKind::Variable && as<Variable>(e).is_temporary) {
      const auto &v = as<Variable>(e);
      if (v.extended_by())
        name = names.emplace_back(mangleTemporary(*v.extended_by(), v.temporary_number()));
    } else {
      prepare_name(e);
      const bool is_structor = e.kind == DeclKind::Function && isStructor(as<Function>(e));
      name = names.emplace_back(mangle(e, is_structor ? Variant::Base : Variant::Complete));
    }
    setName(e, name);
  }
  return symbol_names[e.name_number - 1];
}

void Lowering::setName(const Entity &e, std::string_view name) {
  symbol_names.push_back(name);
  e.name_number = uint32_t(symbol_names.size());
}

// "extern template": the definitions that are not inline are in another file.
static bool isInOtherFile(const Instance *i) { return i && i->is_extern; }

// What is defaulted in the class is no part of an instantiation.
static bool isMemberInOtherFile(const Function &f) {
  return isInOtherFile(f.parent->instance) && !(f.is_defaulted && !f.is_defaulted_later);
}

DataLinkage Lowering::linkageOf(const Entity &e) {
  if (e.attrs.rare->is_weakref)
    return DataLinkage::Strong;
  if (e.linkage == hir::Linkage::Internal)
    return DataLinkage::Internal;
  if (e.linkage == hir::Linkage::None) {
    // A static variable of a function.
    const auto &v = as<Variable>(e);
    if (v.extended_by())
      return linkageOf(*v.extended_by()) == DataLinkage::LinkOnce ? DataLinkage::LinkOnce : DataLinkage::Internal;
    if (v.is_temporary || !v.function || !options.is_cxx || linkageOf(*v.function) != DataLinkage::LinkOnce)
      return DataLinkage::Internal;
    return DataLinkage::LinkOnce;
  }
  if (options.is_cxx && !e.is_extern_c && !hasExternalName(e))
    return DataLinkage::Internal;
  return e.is_linkonce ? DataLinkage::LinkOnce : DataLinkage::Strong;
}

Visibility Lowering::visibilityWith(uint8_t limits, bool is_definition) const {
  // What another file defines can have a visibility that no attribute here tells.
  const Visibility by_option =
      limits & hir::LimitedByOption && is_definition ? options.visibility : Visibility::Default;
  if (limits & hir::LimitedToHidden || by_option == Visibility::Hidden)
    return Visibility::Hidden;
  return limits & hir::LimitedToProtected ? Visibility::Protected : by_option;
}

TLSModel Lowering::promisedModel(const Entity &e, TLSModel model) const {
  const TLSKind promised = e.attrs.tls_model == TLSKind::None ? options.tls_model : e.attrs.tls_model;
  return promised == TLSKind::LocalExec     ? TLSModel::LocalExec
         : promised == TLSKind::InitialExec ? std::min(model, TLSModel::InitialExec)
                                            : model;
}

Visibility Lowering::visibilityOf(const Entity &e, bool is_definition) const {
  const Function *const f =
      options.hides_inlines && is_definition && e.kind == DeclKind::Function ? as<Function>(&e) : nullptr;
  // An attribute of the class does not matter to its inline functions.
  if (f && f->is_inline && !f->attrs.gnu_inline && !(f->instance && f->instance->is_explicit_instantiation) &&
      !f->attrs.visibility)
    return Visibility::Hidden;
  return visibilityWith(hir::visibilityLimits(e), is_definition);
}

// The classes whose tables another file has, or that have none.
bool Lowering::isDefinedElsewhere(const Record &r) const {
  if (isInOtherFile(r.instance))
    return true;
  // The definition of the key function may wait; "inline" there means that no other file has to have the tables.
  if (r.key_function && !r.key_function->is_defined)
    find_definition(*r.key_function);
  return r.key_function && !r.key_function->is_defined;
}

static DataLinkage linkageOfTables(const Record &r) {
  if (r.linkage == hir::Linkage::Internal || !hasExternalName(r.type))
    return DataLinkage::Internal;
  return r.key_function && r.key_function->is_defined && !r.key_function->is_linkonce ? DataLinkage::Strong
                                                                                      : DataLinkage::LinkOnce;
}

uint32_t Lowering::namedSymbol(const std::string &name) {
  if (auto it = externals.find(name); it != externals.end())
    return it->second;
  const uint32_t symbol = addSymbol(nullptr, GlobalKind::Declaration);
  externals.emplace(names.emplace_back(name), symbol);
  Global &g = globals[symbol];
  g.name = arena.save(name);
  g.binding = Binding::Global;
  SymbolInfo &s = m.editSymbol(symbol);
  s.is_object = s.is_non_null = true;
  s.is_dso_local = !options.pic_level;
  return symbol;
}

uint32_t Lowering::handleSymbol() {
  const uint32_t symbol = namedSymbol("__dso_handle");
  globals[symbol].visibility = Visibility::Hidden;
  m.editSymbol(symbol).is_dso_local = true;
  return symbol;
}

uint32_t Lowering::cpuModelSymbol(std::string_view name) {
  const uint32_t symbol = librarySymbol(name);
  m.editSymbol(symbol).is_dso_local = true;
  return symbol;
}

// The group with the name of the symbol.
uint32_t Lowering::comdatOf(uint32_t symbol) {
  auto [it, is_new] = comdats.try_emplace(symbol);
  if (is_new)
    it->second = m.comdats.push({symbol, false}) + 1;
  return it->second;
}

// Of a definition without an entity.
void Lowering::setLinkage(uint32_t symbol, DataLinkage linkage) {
  Global &g = globals[symbol];
  g.binding = linkage == DataLinkage::Strong     ? Binding::Global
              : linkage == DataLinkage::LinkOnce ? Binding::Weak
                                                 : Binding::Local;
  if (linkage != DataLinkage::Internal)
    g.visibility = options.visibility;
  if (linkage == DataLinkage::LinkOnce)
    g.comdat = comdatOf(symbol);
  m.editSymbol(symbol).is_dso_local =
      linkage == DataLinkage::Internal || !options.pic_level || (options.is_pie && !isCoalesced(linkage));
}

void Lowering::setVisibility(uint32_t symbol, QualType type) {
  if (globals[symbol].binding != Binding::Local)
    globals[symbol].visibility = visibilityWith(hir::visibilityLimits(type), /*is_definition=*/true);
}

void Lowering::defineBytes(uint32_t symbol, const uint8_t *bytes, uint64_t size, uint32_t align, DataLinkage linkage) {
  Global &g = globals[symbol];
  g.kind = GlobalKind::Variable;
  g.is_constant = true;
  g.align = std::countr_zero(align);
  g.size = size;
  g.bytes = bytes;
  setLinkage(symbol, linkage);
  SymbolInfo &s = m.editSymbol(symbol);
  s.is_constant = true;
  s.align = g.align;
  s.size = size;
  defined_symbols.push(symbol);
}

void Lowering::defineData(uint32_t symbol, std::span<const TableWord> words, DataLinkage linkage) {
  uint8_t *bytes = zeroBytes(8 * words.size());
  const uint32_t first_reloc = m.data_relocs.size();
  for (size_t i = 0; i != words.size(); ++i)
    if (words[i].symbol == ~0u)
      memcpy(bytes + 8 * i, &words[i].value, 8);
    else
      m.data_relocs.push({uint32_t(8 * i), words[i].symbol, words[i].value});
  defineBytes(symbol, bytes, 8 * words.size(), 8, linkage);
  globals[symbol].first_reloc = first_reloc;
  globals[symbol].num_relocs = m.data_relocs.size() - first_reloc;
}

//===----------------------------------------------------------------------===//
// Constructors and destructors
//===----------------------------------------------------------------------===//

// Whether the constructor for complete objects is another function than that for bases.
bool Lowering::hasTwoBodies(const Function &f) {
  return !f.parent->virtual_bases.empty() || (f.instance && f.instance->is_explicit_instantiation) ||
         isInOtherFile(f.parent->instance) ||
         // Used before a definition made it inline.
         (linkageOf(f) != DataLinkage::Strong && variants.contains({&f, Variant::Complete}));
}

uint32_t Lowering::symbolOf(const Function &f, Variant variant) {
  if (isStructor(f) && f.type->convention != CallConv::Default)
    fail("calling convention of a constructor or destructor");
  if (!isStructor(f) || variant == Variant::Base)
    return symbolOf(as<Entity>(f));
  if (!f.is_defined && !variants.contains({&f, variant}))
    find_definition(f);
  const DataLinkage linkage = linkageOf(f);
  if (variant == Variant::Complete && linkage != DataLinkage::Strong && !hasTwoBodies(f))
    return symbolOf(as<Entity>(f));
  auto [it, is_new] = variants.try_emplace({&f, variant});
  if (!is_new)
    return it->second;
  // The body is that of the base variant.
  symbolOf(as<Entity>(f));
  const std::string name = mangle(f, variant);
  const uint32_t symbol = addSymbol(&f, GlobalKind::Declaration);
  externals.emplace(names.emplace_back(name), symbol);
  globals[symbol].name = arena.save(name);
  variants[{&f, variant}] = symbol;
  if (variant == Variant::Deleting && (linkage != DataLinkage::Strong || f.is_defined) && !isMemberInOtherFile(f))
    pending_helpers.push_back([this, &f, symbol] {
      defineHelper(symbol, f,
                   [this, &f](FunctionInfo &info, Func &out) { lowerDeletingDestructor(*this, f, info, out); });
    });
  return symbol;
}

// A function that has no body in the source.
void Lowering::defineHelper(uint32_t symbol, const Function &f,
                            const std::function<void(FunctionInfo &, Func &)> &lower) {
  Global &g = globals[symbol];
  g.kind = GlobalKind::Function;
  defined_symbols.push(symbol);
  FunctionInfo info{};
  info.is_local = linkageOf(f) == DataLinkage::Internal;
  info.no_inline = options.no_inline;
  info.no_red_zone = options.no_red_zone;
  info.has_unwind_table = options.unwind_tables;
  info.frame_pointer = options.frame_pointer;
  info.no_tail_calls = !options.tail_calls;
  info.stack_protector = options.stack_protector;
  info.is_discardable = false;
  info.subprogram = subprogramOf(f, symbol, empty_body);
  funcs.emplace_back().setArena(arena);
  lower(info, funcs.back());
  funcs.back().index = m.editSymbol(symbol).function = m.functions.push(info);
}

// f.resume and f.destroy
void Lowering::defineCoroutine(const Function &f, const Body &body, uint32_t symbol, CoroutineFrame &frame) {
  const std::string name(globals[symbol].name);
  frame.resume = namedSymbol(name + ".resume"), frame.destroy = namedSymbol(name + ".destroy");
  defineHelper(frame.resume, f, [&](FunctionInfo &info, Func &out) { lowerResume(*this, f, body, frame, info, out); });
  defineHelper(frame.destroy, f, [&](FunctionInfo &info, Func &out) { lowerDestroy(*this, f, frame, info, out); });
  for (uint32_t s : {frame.resume, frame.destroy}) {
    // In another function, the calls that must be tail calls would not be at its end.
    FunctionInfo &info = m.functions[m.symbols[s].function];
    info.is_local = info.no_inline = true;
    setLinkage(s, DataLinkage::Internal);
  }
  forgetSlots(f, body);
}

// `body`: set while the function is defined.
uint32_t Lowering::thunkSymbol(const Function &f, Variant variant, Adjustment object, Adjustment result,
                               const Body *body) {
  const uint32_t symbol = namedSymbol(mangleThunk(f, variant, object, result));
  // Nothing can pass a variable number of arguments on: the definition makes a copy of itself.
  const bool is_copy = f.type->is_variadic;
  if (is_copy && !body)
    return symbolOf(f, variant), symbol;
  if (!defined_names.insert(symbol).second)
    return symbol;
  // That of a member of an instance can stand behind the class.
  if (!f.is_defined)
    find_definition(f);
  // Functions of other files come with their thunks.
  const DataLinkage linkage = linkageOf(f);
  const bool is_here = linkage == DataLinkage::Strong ? f.is_defined : !isMemberInOtherFile(f);
  symbolOf(f, variant);
  auto define = [=, this, &f] {
    // The body may not have been read yet. If a parameter has no complete type, that will be an error.
    for (const QualType p : f.type->params) {
      if (p->isRecord() && !p->record->is_complete)
        define_class(*p->record);
      if (p->isRecord() && !p->record->is_complete)
        return;
    }
    defineHelper(symbol, f, [&](FunctionInfo &info, Func &out) {
      lowerThunk(*this, f, is_copy ? body : nullptr, variant, object, result, info, out);
    });
    setLinkage(symbol, linkage);
    if (linkage != DataLinkage::Internal)
      globals[symbol].visibility = visibilityOf(f, /*is_definition=*/true);
  };
  if (is_here && is_copy)
    forgetSlots(f, *body), define();
  else if (is_here)
    pending_helpers.push_back(define);
  return symbol;
}

uint32_t Lowering::arrayDestructorSymbol(QualType array) {
  auto [it, is_new] = array_destructors.try_emplace(array->canonical);
  if (!is_new)
    return it->second;
  const std::string name = "__array_destructor." + std::to_string(array_destructors.size());
  const uint32_t symbol = it->second = namedSymbol(name);
  const Function &f = *elementOf(array)->record->destructor;
  pending_helpers.push_back([=, this, &f] {
    defineHelper(symbol, f, [&](FunctionInfo &info, Func &out) { lowerArrayDestructor(*this, f, array, info, out); });
    m.functions[m.symbols[symbol].function].is_local = true;
    setLinkage(symbol, DataLinkage::Internal);
  });
  return symbol;
}

uint32_t Lowering::noopCoroutineSymbol(const Function &user) {
  const uint32_t frame = namedSymbol(".LNoopCoro.Frame.Const");
  if (!defined_names.insert(frame).second)
    return frame;
  const uint32_t function = namedSymbol("__NoopCoro_ResumeDestroy");
  pending_helpers.push_back([=, this, &user] {
    defineHelper(function, user, [&](FunctionInfo &info, Func &out) { lowerNoopCoroutine(*this, user, info, out); });
    FunctionInfo &info = m.functions[m.symbols[function].function];
    info.is_local = true, info.subprogram = ~0u;
    setLinkage(function, DataLinkage::Internal);
  });
  const TableWord word{0, function};
  defineData(frame, std::array{word, word}, DataLinkage::Internal);
  globals[frame].is_private = true;
  return frame;
}

uint32_t Lowering::threadWrapperSymbol(const Variable &v) {
  const Function &f = *v.thread_wrapper();
  if (!f.name_number) {
    setName(f, names.emplace_back(mangleVariable("TW", v)));
    wrapped_variables.push_back(&v);
    symbolOf(v);
  }
  return symbolOf(as<Entity>(f));
}

// Other files call `function` by the name of the variable that they use.
void Lowering::addThreadInitializer(const Variable &v, uint32_t function) {
  thread_initialized.insert(&v);
  const uint32_t symbol = namedSymbol(mangleVariable("TH", v));
  Global &g = globals[symbol];
  g.kind = GlobalKind::Alias;
  g.first_reloc = m.data_relocs.push({0, function, 0}), g.num_relocs = 1;
  defined_symbols.push(symbol);
  setLinkage(symbol, linkageOf(v));
  if (g.binding != Binding::Local)
    g.visibility = visibilityOf(v, /*is_definition=*/true);
  // The function is in no group.
  g.comdat = {};
}

// At the end, when it is known what initializes the variables.
void Lowering::defineThreadWrappers() {
  for (const Variable *v : wrapped_variables) {
    // On macOS the file with the variable has its wrapper.
    if (m.target.isMacOS() && !v->is_defined)
      continue;
    const bool is_known = thread_initialized.contains(v), is_other = !v->is_defined;
    uint32_t initializer = ~0u;
    if (is_known || is_other) {
      initializer = namedSymbol(mangleVariable("TH", *v));
      if (!is_known) {
        globals[initializer].binding = Binding::Weak;
        m.editSymbol(initializer).is_non_null = m.editSymbol(initializer).is_dso_local = false;
      }
    }
    defineHelper(threadWrapperSymbol(*v), *v->thread_wrapper(), [&](FunctionInfo &info, Func &out) {
      lowerThreadWrapper(*this, *v, initializer, is_known, info, out);
    });
  }
}

uint32_t Lowering::guardSymbol(const Variable &v) {
  const uint32_t symbol = namedSymbol(mangleVariable("GV", v));
  if (!defined_names.insert(symbol).second)
    return symbol;
  const DataLinkage linkage = linkageOf(v);
  defineBytes(symbol, nullptr, 8, 8, linkage);
  Global &g = globals[symbol];
  SymbolInfo &s = m.editSymbol(symbol);
  g.is_constant = s.is_constant = false;
  g.is_zero = true;
  if (linkage != DataLinkage::Internal)
    g.visibility = visibilityOf(v, /*is_definition=*/true);
  if (v.tls != TLSKind::None) {
    g.is_tls = true;
    const bool is_general = m.target.isMacOS() || (options.pic_level && !options.is_pie);
    s.tls = promisedModel(v, is_general ? TLSModel::GeneralDynamic : TLSModel::LocalExec);
  }
  if (linkage == DataLinkage::LinkOnce)
    globals[symbol].comdat = comdatOf(symbolOf(v)); // symbolOf may add a global.
  return symbol;
}

//===----------------------------------------------------------------------===//
// Virtual tables
//===----------------------------------------------------------------------===//

uint32_t Lowering::tableSymbol(const Record &r) {
  const uint32_t symbol = namedSymbol(mangleSpecial("TV", r.type));
  if (!std::exchange(r.is_vtable_needed, true))
    pending_tables.push_back(&r);
  return symbol;
}

uint32_t Lowering::tableOfTablesSymbol(const Record &r) {
  const uint32_t symbol = namedSymbol(mangleSpecial("TT", r.type));
  if (defined_names.insert(symbol).second)
    pending_table_tables.push_back(&r);
  return symbol;
}

std::vector<TableWord> Lowering::tableWords(const Record &r, const VTableGroup &group) {
  std::vector<TableWord> words;
  for (const VTableSlot &slot : group.slots) {
    if (slot.kind == VTableSlot::Offset) {
      words.push_back({slot.value});
    } else if (slot.kind == VTableSlot::TypeInfo) {
      words.push_back(options.rtti ? TableWord{0, typeInfoSymbol(r.type)} : TableWord{});
    } else if (!slot.function) {
      words.push_back({});
    } else if (slot.function->is_pure) {
      words.push_back({0, librarySymbol("__cxa_pure_virtual")});
    } else if (slot.function->is_deleted) {
      words.push_back({0, librarySymbol("__cxa_deleted_virtual")});
    } else if (slot.object || slot.result) {
      words.push_back({0, thunkSymbol(*slot.function, slot.variant, slot.object, slot.result)});
    } else {
      words.push_back({0, symbolOf(*slot.function, slot.variant)});
    }
  }
  return words;
}

const VTableGroup &Lowering::groupOf(const Record &r) {
  auto [it, is_new] = groups.try_emplace(&r);
  if (is_new)
    it->second = vtableGroup(r);
  return it->second;
}

void Lowering::defineTable(const Record &r) {
  if (isDefinedElsewhere(r))
    return;
  defineData(tableSymbol(r), tableWords(r, groupOf(r)), linkageOfTables(r));
  setVisibility(tableSymbol(r), r.type);
  // Other files expect it with the table.
  if (!r.virtual_bases.empty())
    tableOfTablesSymbol(r);
}

// The tables of the base while its constructor runs in an object of the class `complete`.
uint32_t Lowering::constructionTable(const Record &complete, const VTTEntry &e, const VTableGroup &group) {
  const uint32_t symbol = namedSymbol(mangleConstructionTable(complete, e.group.offset, *e.group.record));
  if (defined_names.insert(symbol).second) {
    defineData(symbol, tableWords(*e.group.record, group), linkageOfTables(complete));
    setVisibility(symbol, complete.type);
  }
  return symbol;
}

void Lowering::defineTableOfTables(const Record &r) {
  if (isDefinedElsewhere(r))
    return;
  std::vector<TableWord> words;
  const VTableGroup &own = groupOf(r);
  for (const VTTEntry &e : vttLayout(r).entries) {
    if (e.group.record == &r) {
      words.push_back({8 * int64_t(own.addressPoint(e.base)), tableSymbol(r)});
      continue;
    }
    const VTableGroup group = constructionGroup(r, e.group, e.is_group_virtual);
    words.push_back({8 * int64_t(group.addressPoint(e.base)), constructionTable(r, e, group)});
  }
  defineData(tableOfTablesSymbol(r), words, linkageOfTables(r));
  setVisibility(tableOfTablesSymbol(r), r.type);
}

//===----------------------------------------------------------------------===//
// Types at run time
//===----------------------------------------------------------------------===//

// The runtime library has those of builtin types, and of pointers to them and to constant ones.
static bool isInLibrary(QualType t) {
  if (t->isPointer() && !(t.element().quals() & ~unsigned(QualType::Const)))
    t = t.element().unqualified();
  return t->isVoid() || (t->isBuiltinInteger() && !t->isBitInt()) || t->isFloat() || t->isNullPtr();
}

static bool containsIncompleteClass(Lowering &l, QualType t) {
  if (t->isRecord() && !t->record->is_complete && !t->record->instance)
    l.define_class(*t->record);
  if (t->isRecord())
    return !t->record->is_complete;
  if (t->isPointer())
    return containsIncompleteClass(l, t.element());
  if (t->isMemberPointer())
    return containsIncompleteClass(l, t.element()) || containsIncompleteClass(l, t->params[0]);
  return false;
}

// An array with the qualifiers of its elements, which have none in the result.
static QualType withQualifiersOutside(std::deque<Type> &types, QualType array) {
  const QualType e = array.element(), element = e->isArray() ? withQualifiersOutside(types, e) : e;
  Type &plain = types.emplace_back(*array.operator->());
  plain.element = element->canonical;
  plain.canonical = &plain;
  return {&plain, element.quals()};
}

// Of a reference: that of what it refers to.
uint32_t Lowering::typeInfoSymbol(QualType t) {
  t = t->isReference() ? t.element()->canonical : t->canonical;
  const uint32_t symbol = namedSymbol(mangleSpecial("TI", t));
  if (defined_names.insert(symbol).second && !isInLibrary(t))
    pending_types.push_back(t);
  return symbol;
}

void Lowering::defineTypeInfo(QualType t) {
  const Record *r = t->isRecord() ? t->record : nullptr;
  DataLinkage linkage = DataLinkage::LinkOnce;
  if (containsIncompleteClass(*this, t) || !hasExternalName(t))
    linkage = DataLinkage::Internal;
  else if (r && r->is_dynamic && isDefinedElsewhere(*r))
    return;
  else if (r && r->is_dynamic)
    linkage = linkageOfTables(*r);

  std::string name = mangleType(t);
  // libstdc++ compares the addresses of names that begin so: another file can have another type of this name.
  if (!hasExternalName(t) && !m.target.isMacOS())
    name.insert(name.begin(), '*');
  const uint32_t name_symbol = namedSymbol(mangleSpecial("TS", t));
  defineBytes(name_symbol, reinterpret_cast<const uint8_t *>(arena.save(name).data()), name.size() + 1, 1, linkage);

  std::string kind;
  std::vector<TableWord> words{{}, {0, name_symbol}};
  // The highest bit tells the library of Apple to compare the names, as other images may have the type, too.
  const bool compares_names = m.target.isMacOS() && linkage == DataLinkage::LinkOnce &&
                              visibilityWith(hir::visibilityLimits(t), /*is_definition=*/true) == Visibility::Default;
  if (compares_names)
    words[1].value = INT64_MIN;
  auto qualified = [&](QualType to) {
    if (to->isArray())
      to = withQualifiersOutside(plain_types, to);
    int64_t flags = (to.isConst() ? 1 : 0) | (to.isVolatile() ? 2 : 0) | (to.quals() & QualType::Restrict ? 4 : 0);
    if (containsIncompleteClass(*this, to))
      flags |= 8;
    QualType target = to->canonical;
    if (to->isFunction() && to.isNoexcept()) {
      flags |= 0x40;
      Type &plain = plain_types.emplace_back(*to.operator->());
      plain.is_noexcept = false;
      plain.canonical = &plain;
      target = &plain;
    }
    if (t->isMemberPointer() && containsIncompleteClass(*this, t->params[0]))
      flags |= 0x10;
    words.push_back({flags});
    words.push_back({0, typeInfoSymbol(target)});
  };
  if (t->isPointer()) {
    kind = "__pointer";
    qualified(t.element());
  } else if (t->isMemberPointer()) {
    kind = "__pointer_to_member";
    qualified(t.element());
    words.push_back({0, typeInfoSymbol(t->params[0])});
  } else if (t->isArray()) {
    kind = "__array";
  } else if (t->isFunction()) {
    kind = "__function";
  } else if (t->isEnum()) {
    kind = "__enum";
  } else if (!r) {
    kind = "__fundamental";
  } else if (!r->is_complete || r->bases.empty()) {
    kind = "__class";
  } else if (const BaseClass &b = r->bases[0]; r->bases.size() == 1 && !b.is_virtual && b.access == Access::Public &&
                                               (b.record->is_empty || b.record->is_dynamic == r->is_dynamic)) {
    kind = "__si_class";
    words.push_back({0, typeInfoSymbol(b.record->type)});
  } else {
    kind = "__vmi_class";
    // Whether a class is a base more than once, by virtual ways or others.
    unsigned flags = 0;
    DenseSet<const Record *> virtuals, others;
    auto visit = [&](auto &self, const BaseClass &base) -> void {
      if (base.is_virtual) {
        if (!virtuals.insert(base.record).second)
          flags |= 2;
        else if (others.contains(base.record))
          flags |= 1;
      } else if (!others.insert(base.record).second || virtuals.contains(base.record)) {
        flags |= 1;
      }
      for (const BaseClass &next : base.record->bases)
        self(self, next);
    };
    for (const BaseClass &base : r->bases)
      visit(visit, base);
    words.push_back({int64_t(uint64_t(r->bases.size()) << 32 | flags)});
    for (const BaseClass &base : r->bases) {
      const int64_t offset = base.is_virtual ? findVirtualBase(*r, base.record)->vbase_offset : int64_t(base.offset);
      words.push_back({0, typeInfoSymbol(base.record->type)});
      words.push_back({offset * 256 | (base.is_virtual ? 1 : 0) | (base.access == Access::Public ? 2 : 0)});
    }
  }
  const std::string table = "_ZTVN10__cxxabiv1" + std::to_string(kind.size() + 10) + kind + "_type_infoE";
  words[0] = {16, namedSymbol(table)};
  const uint32_t symbol = typeInfoSymbol(t);
  defineData(symbol, words, linkage);
  setVisibility(symbol, t), setVisibility(name_symbol, t);
  // Then no other image needs the symbols, except those of an explicit instantiation.
  if (compares_names && !(r && r->is_dynamic && r->instance && r->instance->is_explicit_instantiation))
    globals[symbol].visibility = globals[name_symbol].visibility = Visibility::Hidden;
}

// What was referred to since the last call. Returns false if there was nothing.
bool Lowering::defineTables() {
  bool has_changed = false;
  for (;;) {
    if (!unsupported.empty())
      return false;
    if (!pending_helpers.empty()) {
      const auto helpers = std::exchange(pending_helpers, {});
      for (const auto &define : helpers)
        define();
    } else if (!pending_tables.empty()) {
      const Record &r = *pending_tables.back();
      pending_tables.pop_back();
      defineTable(r);
    } else if (!pending_table_tables.empty()) {
      const Record &r = *pending_table_tables.back();
      pending_table_tables.pop_back();
      defineTableOfTables(r);
    } else if (!pending_types.empty()) {
      const QualType t = pending_types.back();
      pending_types.pop_back();
      defineTypeInfo(t);
    } else {
      return has_changed;
    }
    has_changed = true;
  }
}

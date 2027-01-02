//===- ModuleFile.cpp - A module in a file --------------------------------===//
#include "IR/ModuleFile.h"

namespace lamvil {
namespace {
// Tells files of other builds apart as long as a changed struct has a new size.
constexpr uint64_t magic = [] {
  uint64_t h = 0x6c69766d616c;
  for (size_t size :
       {sizeof(Op), sizeof(TypeInfo), sizeof(CallInfo), sizeof(SymbolInfo), sizeof(FunctionInfo), sizeof(ABIInfo),
        sizeof(Definition), sizeof(Func), sizeof(DebugEntry), size_t(Intrinsic::Strnlen)})
    h = h * 1000003 + size;
  return h;
}();

struct Writer {
  ByteWriter &out;

  void bytes(const void *data, uint64_t n) {
    out.align(8);
    out.append(data, n);
  }
  template <class T> void operator()(const T &x) {
    static_assert(std::is_trivially_copyable_v<T>);
    out.append(&x, sizeof(x));
  }
  template <class T, class Id> void operator()(const Vec<T, Id> &a) {
    (*this)(a.size());
    if (!a.empty())
      bytes(a.begin(), uint64_t(a.size()) * sizeof(T));
  }
  template <class T, class Id> void operator()(const OwnedVec<T, Id> &a) {
    (*this)(static_cast<const Vec<T, Id> &>(a));
  }
  template <class T, class Id> void operator()(const SharedArray<T, Id> &a) {
    (*this)(a.size());
    for (uint32_t i = 0; i != a.size(); ++i)
      (*this)(a[Id(i)]);
  }
  void operator()(const std::string_view &s) {
    (*this)(uint32_t(s.size()));
    out.append(s.data(), s.size());
  }
  void data(const uint8_t *data, uint64_t size) {
    if (data)
      bytes(data, size);
  }
};

struct Reader {
  const uint8_t *begin, *pos;
  Arena &arena;

  const uint8_t *take(uint64_t n) { return std::exchange(pos, pos + n); }
  const uint8_t *bytes(uint64_t n) {
    pos = begin + ((pos - begin + 7) & ~uint64_t(7));
    return take(n);
  }
  template <class T> void operator()(T &x) { memcpy(&x, take(sizeof(x)), sizeof(x)); }
  template <class T, class Id> void operator()(Vec<T, Id> &a) { read(a, arena); }
  template <class T, class Id> void operator()(OwnedVec<T, Id> &a) {
    read(static_cast<Vec<T, Id> &>(a), malloc_allocator);
  }
  template <class T, class Id, class A> void read(Vec<T, Id> &a, A &allocator) {
    uint32_t n;
    (*this)(n);
    a.clear();
    a.extend(allocator, n);
    if (n)
      memcpy(static_cast<void *>(a.begin()), bytes(uint64_t(n) * sizeof(T)), uint64_t(n) * sizeof(T));
  }
  template <class T, class Id> void operator()(SharedArray<T, Id> &a) {
    uint32_t n;
    (*this)(n);
    T x;
    for (uint32_t i = 0; i != n; ++i) {
      (*this)(x);
      a.push(x);
    }
  }
  void operator()(std::string_view &s) {
    uint32_t n;
    (*this)(n);
    s = {reinterpret_cast<const char *>(take(n)), n};
  }
  void data(const uint8_t *&data, uint64_t size) {
    if (data)
      data = bytes(size);
  }
};
} // namespace

// `v` is a Writer or a Reader. The arrays come with the pointers of their
// elements, which only say whether something follows.
template <class V> static void visit(V &v, ModuleInfo &m, std::vector<Func> &functions) {
  v(m.types), v(m.fields), v(m.calls), v(m.symbols), v(m.data_relocs), v(m.functions), v(m.abis), v(m.params),
      v(m.uses_preserve_none), v(m.cf_protection), v(m.probes_stack), v(m.no_sse), v(m.no_x87), v(m.stack_align);
  v(m.tbaa_types), v(m.tbaa_fields), v(m.tbaa_tags), v(m.errno_tag);
  v(m.definitions), v(m.comdats), v(m.structors), v(m.required_symbols), v(m.source_name), v(m.ident);
  v(m.unit), v(m.files), v(m.locations), v(m.subprograms), v(m.debug_entries);
  for (uint32_t i = 0; i != m.symbols.size(); ++i) {
    SymbolInfo &s = m.editSymbol(i);
    v(s.name), v.data(s.data, s.size);
  }
  auto visit_reason = [&](const char *&reason) {
    if (!reason)
      return;
    std::string_view s;
    if constexpr (std::is_same_v<V, Writer>)
      s = {reason, strlen(reason) + 1};
    v(s);
    reason = s.data();
  };
  for (ABIInfo &a : m.abis)
    visit_reason(a.unsupported);
  for (FunctionInfo &f : m.functions)
    visit_reason(f.unsupported);
  for (Definition &d : m.definitions)
    v(d.section), v.data(d.data, d.size);
  v(m.unit.producer);
  for (SourceFile &f : m.files)
    v(f.dir), v(f.name);
  for (Subprogram &s : m.subprograms)
    v(s.name), v(s.linkage_name);
  for (DebugEntry &e : m.debug_entries)
    v(e.name);
  for (Func &f : functions)
    f.forEachMember(v);
}

void writeModule(ModuleInfo &m, std::vector<Func> &functions, ByteWriter &out) {
  out.u64(magic);
  out.u32(functions.size());
  Writer v{out};
  visit(v, m, functions);
}

bool readModule(std::span<const uint8_t> file, Arena &arena, ModuleInfo &m, std::vector<Func> &functions) {
  uint64_t file_magic;
  uint32_t num_functions;
  if (file.size() < 12)
    return false;
  memcpy(&file_magic, file.data(), 8);
  memcpy(&num_functions, &file[8], 4);
  if (file_magic != magic)
    return false;
  functions.resize(num_functions);
  for (Func &f : functions)
    f.setArena(arena);
  Reader v{file.data(), file.data() + 12, arena};
  visit(v, m, functions);
  return true;
}
} // namespace lamvil

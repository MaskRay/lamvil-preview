// What __has_feature and __has_extension say for each standard
// RUN: %S/Inputs/verify.py %s -std=c++11
// RUN: %S/Inputs/verify.py %s -std=c++14
// RUN: %S/Inputs/verify.py %s -std=c++17
// RUN: %S/Inputs/verify.py %s -std=c++20
// RUN: %S/Inputs/verify.py %s -std=c++23
// expected-no-diagnostics
#if __has_feature(cxx_relaxed_constexpr) != (__cplusplus >= 201402L)
#error C++14
#endif
#if __has_extension(cxx_generalized_nttp) != (__cplusplus >= 202002L)
#error C++20
#endif
#if __has_builtin(__builtin_coro_noop) != (__cplusplus >= 202002L)
#error coroutines
#endif
#if !__has_builtin(__builtin_source_location) || __has_builtin(__builtin_operator_new) != 201802 || !__has_builtin(__is_same)
#error builtins
#endif
#if __has_extension(cxx_explicit_this_parameter) != (__cplusplus >= 202302L)
#error C++23
#endif
#if !__has_feature(cxx_access_control_sfinae) || !__has_extension(cxx_defaulted_functions) || !__has_feature(cxx_exceptions) || !__has_feature(cxx_rtti)
#error C++11
#endif
#if !__has_feature(enumerator_attributes) || !__has_feature(tls) || !__has_extension(underlying_type)
#error always
#endif
#if __has_feature(c_static_assert) || __has_feature(c_fixed_enum)
#error C
#endif

// A pointer to a function with "const &" and an rvalue: C++20, and an extension before it that SFINAE does not use.
struct RefQualified {
  void f() const &;
};
template <class T> T &&object();
template <class T> auto call(int) -> decltype((object<T>().*&RefQualified::f)(), 1L);
template <class T> char call(...);
static_assert((sizeof(call<RefQualified>(0)) == 1) == (__cplusplus < 202002L), "");
static_assert((sizeof(call<const RefQualified>(0)) == 1) == (__cplusplus < 202002L), "");
static_assert(sizeof(call<const RefQualified &>(0)) == sizeof(long), "");
void callConstRef() { (RefQualified().*&RefQualified::f)(); }

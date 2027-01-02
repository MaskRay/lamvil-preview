// Two declarations of one name in a scope.
// RUN: %S/Inputs/verify.py %s -std=c++20
namespace M {}
namespace MV { int N; }
namespace MF { void N(); }
namespace MT { typedef int N; }
namespace MC { struct N; }
namespace MX { template <class T> struct N; }
struct BV { int N; }; struct BF { void N(); void N(int); }; struct BT { typedef int N; }; struct BC { struct N; };
namespace n0 { static int N; int N; } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n1 { static int N; int N = 3; } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n2 { static const int N = 1; const int N; } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n3 { extern const int N; static const int N = 1; } // expected-error {{static declaration of 'N' follows non-static declaration}}
namespace n4 { static int N = 2; int N = 1; } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n5 { struct A { template <class T> using N = T; template <class T> using N = T; }; }
namespace n6 { struct A { template <class T> using N = T; template <class T, class U> using N = T; }; } // expected-error {{too many template parameters in template redeclaration}}
namespace n7 { struct A { template <class T> using N = T; template <class T> using N = T; N<int> x; }; }
namespace n8 { template <class U> struct A { template <class T> using N = T; template <class T> using N = T; N<int> x; }; A<int> a; }
namespace n9 { struct A { static int N; static int N; }; } // expected-error {{duplicate member 'N'}}
namespace n10 { struct A { template <class T> static int N; template <class T> static int N; }; } // expected-error {{duplicate member 'N'}}
namespace n11 { struct A { typedef int N; typedef char N; }; } // expected-error {{typedef redefinition with different types ('char' vs 'int')}}
namespace n12 { struct A { using N = char; using N = int; }; } // expected-error {{type alias redefinition with different types ('int' vs 'char')}}
namespace n13 { int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n14 { int N; extern "C" int N; } // expected-error {{declaration of 'N' has a different language linkage}}
namespace n15 { int N; static int N; } // expected-error {{static declaration of 'N' follows non-static declaration}}
namespace n16 { int N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n17 { int N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n18 { extern int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n19 { extern int N; extern "C" int N; } // expected-error {{declaration of 'N' has a different language linkage}}
namespace n20 { extern int N; static int N; } // expected-error {{static declaration of 'N' follows non-static declaration}}
namespace n21 { extern int N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n22 { extern int N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n23 { void N(); template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n24 { void N(); extern "C" void N(); } // expected-error {{declaration of 'N' has a different language linkage}}
namespace n25 { void N(); template <class T> struct N<T *>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a function template}}
namespace n26 { void N(); template <> struct N<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a function template}}
namespace n27 { void N() {} template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n28 { void N() {} extern "C" void N(); } // expected-error {{declaration of 'N' has a different language linkage}}
namespace n29 { void N() {} template <class T> struct N<T *>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a function template}}
namespace n30 { struct N; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'n30::N')}}
namespace n31 { struct N; typedef char N; } // expected-error {{typedef redefinition with different types ('char' vs 'n31::N')}}
namespace n32 { struct N; using N = int; } // expected-error {{typedef redefinition with different types ('int' vs 'n32::N')}}
namespace n33 { struct N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n34 { struct N; using MX::N; }
namespace n35 { struct N {}; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'n35::N')}}
namespace n36 { struct N {}; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n37 { struct N {}; using MX::N; }
namespace n38 { union N; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'n38::N')}}
namespace n39 { union N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n40 { union N; using MX::N; }
namespace n41 { enum N {}; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'n41::N')}}
namespace n42 { enum N {}; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n43 { enum N {}; using MX::N; }
namespace n44 { enum N {}; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n45 { enum N {}; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{use of 'N' with tag type that does not match previous declaration}}
namespace n46 { enum class N; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'n46::N')}}
namespace n47 { enum class N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n48 { enum class N; using MX::N; }
namespace n49 { enum class N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n50 { enum class N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{use of 'N' with tag type that does not match previous declaration}}
namespace n51 { enum { N }; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n52 { enum { N }; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n53 { enum { N }; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n54 { typedef int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n55 { typedef int N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n56 { typedef int N; template <> struct N<int>; } // expected-error {{definition of type 'N' conflicts with typedef of the same name}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n57 { typedef char N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n58 { typedef char N; using MT::N; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n59 { typedef char N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n60 { typedef char N; template <> struct N<int>; } // expected-error {{definition of type 'N' conflicts with typedef of the same name}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n61 { using N = int; typedef char N; } // expected-error {{type alias redefinition with different types ('char' vs 'int')}}
namespace n62 { using N = int; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n63 { using N = int; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n64 { using N = int; template <> struct N<int>; } // expected-error {{definition of type 'N' conflicts with type alias of the same name}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n65 { namespace N {} template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n66 { namespace N {} using MT::N; }
namespace n67 { namespace N {} template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n68 { namespace N {} template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n69 { namespace N = M; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n70 { namespace N = M; using MT::N; }
namespace n71 { namespace N = M; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n72 { template <class T> struct N; enum { N }; } // expected-error {{redefinition of 'N'}}
namespace n73 { template <class T> struct N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n74 { template <class T> struct N; using MC::N; }
namespace n75 { template <class T> struct N {}; enum { N }; } // expected-error {{redefinition of 'N'}}
namespace n76 { template <class T> struct N {}; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n77 { template <class T> struct N {}; using MC::N; }
namespace n78 { template <class T> void N(T); template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n79 { template <class T> int N; enum { N }; } // expected-error {{redefinition of 'N'}}
namespace n80 { template <class T> int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n81 { template <class T> int N; using MC::N; }
namespace n82 { template <class T> using N = T; enum { N }; } // expected-error {{redefinition of 'N'}}
namespace n83 { template <class T> using N = T; using MC::N; }
namespace n84 { template <class T> concept N = true; enum { N }; } // expected-error {{redefinition of 'N'}}
namespace n85 { template <class T> concept N = true; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n86 { template <class T> concept N = true; using MC::N; }
namespace n87 { template <class T> concept N = true; template <class T> struct N<T *>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a concept}}
namespace n88 { template <class T> concept N = true; template <> struct N<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a concept}}
namespace n90 { using MV::N; typedef int N; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n91 { using MV::N; template <class T> struct N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n92 { using MV::N; template <class T> struct N {}; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n93 { using MV::N; template <class T> void N(T); } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n94 { using MV::N; template <class T> int N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n95 { using MV::N; using MF::N; }
namespace n96 { using MV::N; template <class T> struct N<T *>; } // expected-error {{declaration conflicts with target of using declaration already in scope}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n97 { using MV::N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n98 { using MF::N; typedef int N; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n99 { using MF::N; template <class T> struct N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n100 { using MF::N; template <class T> struct N<T *>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'N' refers to a function template}}
namespace n101 { using MT::N; typedef char N; } // expected-error {{typedef redefinition with different types ('char' vs 'int')}}
namespace n102 { using MT::N; namespace N = M; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n103 { using MT::N; template <class T> struct N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n104 { using MT::N; template <class T> struct N<T *>; } // expected-error {{declaration conflicts with target of using declaration already in scope}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n105 { using MT::N; template <> struct N<int>; } // expected-error {{declaration conflicts with target of using declaration already in scope}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n106 { using MC::N; typedef int N; } // expected-error {{typedef redefinition with different types ('int' vs 'MC::N')}}
namespace n107 { using MC::N; namespace N = M; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n108 { using MC::N; template <class T> struct N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n109 { using MC::N; template <class T> struct N<T *>; } // expected-error {{declaration conflicts with target of using declaration already in scope}} // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n110 { using MX::N; struct N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n111 { using MX::N; struct N {}; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n112 { using MX::N; union N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n113 { using MX::N; enum N {}; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n114 { using MX::N; enum class N; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n115 { using MX::N; typedef int N; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n116 { extern "C" int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n117 { extern "C" int N; static int N; } // expected-error {{static declaration of 'N' follows non-static declaration}}
namespace n118 { extern "C" int N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n119 { extern "C" int N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n122 { static int N; template <class T> using N = T; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n123 { static int N; template <class T> struct N<T *>; } // expected-error {{explicit specialization of non-template struct 'N'}} // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n124 { static int N; template <> struct N<int>; } // expected-error {{explicit specialization of non-template struct 'N'}}
namespace n125 { struct D : BV, BF, BT, BC { int N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n126 { struct D : BV, BF, BT, BC { static int N; static int N; }; } // expected-error {{duplicate member 'N'}}
namespace n127 { struct D : BV, BF, BT, BC { static int N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n128 { struct D : BV, BF, BT, BC { void N(); template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n129 { struct D : BV, BF, BT, BC { static void N(); template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n130 { struct D : BV, BF, BT, BC { virtual void N(); template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n131 { struct D : BV, BF, BT, BC { struct N; typedef int N; }; } // expected-error {{typedef redefinition with different types ('int' vs 'n131::D::N')}}
namespace n132 { struct D : BV, BF, BT, BC { struct N; typedef char N; }; } // expected-error {{typedef redefinition with different types ('char' vs 'n132::D::N')}}
namespace n133 { struct D : BV, BF, BT, BC { struct N; using N = int; }; } // expected-error {{typedef redefinition with different types ('int' vs 'n133::D::N')}}
namespace n134 { struct D : BV, BF, BT, BC { struct N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n135 { struct D : BV, BF, BT, BC { struct N; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n136 { struct D : BV, BF, BT, BC { struct N {}; typedef int N; }; } // expected-error {{typedef redefinition with different types ('int' vs 'n136::D::N')}}
namespace n137 { struct D : BV, BF, BT, BC { struct N {}; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n138 { struct D : BV, BF, BT, BC { struct N {}; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n139 { struct D : BV, BF, BT, BC { enum N {}; typedef int N; }; } // expected-error {{typedef redefinition with different types ('int' vs 'n139::D::N')}}
namespace n140 { struct D : BV, BF, BT, BC { enum N {}; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n141 { struct D : BV, BF, BT, BC { enum N {}; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n142 { struct D : BV, BF, BT, BC { enum { N }; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n143 { struct D : BV, BF, BT, BC { typedef int N; typedef char N; }; } // expected-error {{typedef redefinition with different types ('char' vs 'int')}}
namespace n144 { struct D : BV, BF, BT, BC { typedef int N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n145 { struct D : BV, BF, BT, BC { typedef char N; typedef int N; }; } // expected-error {{typedef redefinition with different types ('int' vs 'char')}}
namespace n146 { struct D : BV, BF, BT, BC { typedef char N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n147 { struct D : BV, BF, BT, BC { using N = int; typedef char N; }; } // expected-error {{type alias redefinition with different types ('char' vs 'int')}}
namespace n148 { struct D : BV, BF, BT, BC { using N = int; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n149 { struct D : BV, BF, BT, BC { template <class T> struct N; enum { N }; }; } // expected-error {{redefinition of 'N'}}
namespace n150 { struct D : BV, BF, BT, BC { template <class T> struct N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n151 { struct D : BV, BF, BT, BC { template <class T> struct N; using BC::N; }; }
namespace n152 { struct D : BV, BF, BT, BC { template <class T> struct N; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n153 { struct D : BV, BF, BT, BC { template <class T> struct N {}; enum { N }; }; } // expected-error {{redefinition of 'N'}}
namespace n154 { struct D : BV, BF, BT, BC { template <class T> struct N {}; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n155 { struct D : BV, BF, BT, BC { template <class T> struct N {}; using BC::N; }; }
namespace n156 { struct D : BV, BF, BT, BC { template <class T> struct N {}; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n157 { struct D : BV, BF, BT, BC { template <class T> void N(T); template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n158 { struct D : BV, BF, BT, BC { template <class T> void N(T); union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n159 { struct D : BV, BF, BT, BC { template <class T> static int N; enum { N }; }; } // expected-error {{redefinition of 'N'}}
namespace n160 { struct D : BV, BF, BT, BC { template <class T> static int N; template <class T> static int N; }; } // expected-error {{duplicate member 'N'}}
namespace n161 { struct D : BV, BF, BT, BC { template <class T> static int N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n162 { struct D : BV, BF, BT, BC { template <class T> static int N; using BC::N; }; }
namespace n163 { struct D : BV, BF, BT, BC { template <class T> static int N; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n164 { struct D : BV, BF, BT, BC { template <class T> using N = T; enum { N }; }; } // expected-error {{redefinition of 'N'}}
namespace n165 { struct D : BV, BF, BT, BC { template <class T> using N = T; template <class T> using N = T; }; }
namespace n166 { struct D : BV, BF, BT, BC { template <class T> using N = T; union { int N; }; }; } // expected-error {{member of anonymous union redeclares 'N'}}
namespace n167 { struct D : BV, BF, BT, BC { using BV::N; template <class T> struct N; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n168 { struct D : BV, BF, BT, BC { using BV::N; template <class T> struct N {}; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n169 { struct D : BV, BF, BT, BC { using BV::N; template <class T> void N(T); }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n170 { struct D : BV, BF, BT, BC { using BV::N; template <class T> static int N; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n171 { struct D : BV, BF, BT, BC { using BV::N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n172 { struct D : BV, BF, BT, BC { using BV::N; using BF::N; }; }
namespace n173 { struct D : BV, BF, BT, BC { using BF::N; template <class T> struct N; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n174 { struct D : BV, BF, BT, BC { using BF::N; template <class T> static int N; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n175 { struct D : BV, BF, BT, BC { using BT::N; typedef int N; }; } // expected-error {{redefinition of 'N'}}
namespace n176 { struct D : BV, BF, BT, BC { using BT::N; typedef char N; }; } // expected-error {{typedef redefinition with different types ('char' vs 'int')}}
namespace n177 { struct D : BV, BF, BT, BC { using BT::N; using N = int; }; } // expected-error {{redefinition of 'N'}}
namespace n178 { struct D : BV, BF, BT, BC { using BT::N; template <class T> struct N; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n179 { struct D : BV, BF, BT, BC { using BT::N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n180 { struct D : BV, BF, BT, BC { using BT::N; using BF::N; }; }
namespace n181 { struct D : BV, BF, BT, BC { using BC::N; typedef int N; }; } // expected-error {{typedef redefinition with different types ('int' vs 'BC::N')}}
namespace n182 { struct D : BV, BF, BT, BC { using BC::N; template <class T> struct N; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n183 { struct D : BV, BF, BT, BC { using BC::N; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n184 { struct D : BV, BF, BT, BC { int N : 3; template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n185 { struct D : BV, BF, BT, BC { void N() {} template <class T> using N = T; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n186 { struct D : BV, BF, BT, BC { union { int N; }; struct N; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n187 { struct D : BV, BF, BT, BC { union { int N; }; struct N {}; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n188 { struct D : BV, BF, BT, BC { union { int N; }; enum N {}; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n189 { struct D : BV, BF, BT, BC { union { int N; }; template <class T> struct N; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n190 { struct D : BV, BF, BT, BC { union { int N; }; template <class T> struct N {}; }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n191 { struct D : BV, BF, BT, BC { union { int N; }; template <class T> void N(T); }; } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n192 { struct D : BV, BF, BT, BC { union { int N; }; using BV::N; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n193 { struct D : BV, BF, BT, BC { union { int N; }; using BT::N; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n194 { void f() { int N; extern int N; } } // expected-error {{extern declaration of 'N' follows non-extern declaration}}
namespace n195 { void f() { extern int N; int N; } } // expected-error {{non-extern declaration of 'N' follows extern declaration}}
namespace n196 { void f() { extern int N; static int N; } } // expected-error {{static declaration of 'N' follows non-static declaration}}
namespace n197 { void f() { static int N; int N; } } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n198 { void f() { static int N; extern int N; } } // expected-error {{non-static declaration of 'N' follows static declaration}}
namespace n199 { void f() { struct N; using MX::N; } }
namespace n200 { void f() { struct N {}; using MX::N; } }
namespace n201 { void f() { enum N {}; using MX::N; } }
namespace n202 { void f() { typedef char N; using N = int; } } // expected-error {{typedef redefinition with different types ('int' vs 'char')}}
namespace n203 { void f() { using N = int; typedef char N; } } // expected-error {{type alias redefinition with different types ('char' vs 'int')}}
namespace n204 { void f() { namespace N = M; using MT::N; } }
namespace n206 { void f() { using MV::N; typedef int N; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n207 { void f() { using MV::N; typedef char N; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n208 { void f() { using MV::N; using N = int; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n209 { void f() { using MV::N; namespace N = M; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n210 { void f() { using MV::N; using MF::N; } }
namespace n212 { void f() { using MF::N; typedef int N; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n214 { void f() { using MT::N; typedef char N; } } // expected-error {{typedef redefinition with different types ('char' vs 'int')}}
namespace n215 { void f() { using MT::N; namespace N = M; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n216 { void f() { using MC::N; typedef int N; } } // expected-error {{typedef redefinition with different types ('int' vs 'MC::N')}}
namespace n217 { void f() { using MC::N; namespace N = M; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n218 { void f() { using MC::N; using MX::N; } }
namespace n219 { void f() { using MX::N; struct N; } } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n220 { void f() { using MX::N; struct N {}; } } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n221 { void f() { using MX::N; enum N {}; } } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n223 { void f() { using MX::N; typedef int N; } } // expected-error {{redefinition of 'N' as different kind of symbol}}
namespace n224 { void f() { using MX::N; using MC::N; } }
namespace n225 { void f() { struct N *n; using MX::N; } }
namespace n226 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct g<int> {}; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n227 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct g<int> x; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n228 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct h<int> {}; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n229 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct h<int> x; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n230 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct h<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n231 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct C<int> {}; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'C' refers to a concept}}
namespace n232 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct C<int> x; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'C' refers to a concept}}
namespace n233 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct v<int> x; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'v' refers to a variable template}}
namespace n234 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct v<int> {}; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'v' refers to a variable template}}
namespace n235 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; class g<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n236 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <> struct h<int> {}; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n237 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <> struct h<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n238 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <> struct g<int>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n239 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <class T> struct h<T *>; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n240 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct A { friend struct h<int>; }; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n241 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct A { friend struct g<int>; }; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n242 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct A { friend struct C<int>; }; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'C' refers to a concept}}
namespace n243 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; void f() { struct h<int> *p; } } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n244 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; void f() { struct g<int> *p; } } // expected-error {{identifier followed by '<' indicates a class template specialization but 'g' refers to a function template}}
namespace n245 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct A { struct h<int> *p; }; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n246 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; struct A { template <> struct h<int>; }; } // expected-error {{identifier followed by '<' indicates a class template specialization but 'h' refers to a function template}}
namespace n249 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <class T> struct Q {}; void f(int Q) { struct Q<int> x; } } // expected-error {{explicit specialization of non-template struct 'Q'}} // expected-error {{template 'Q' cannot be referenced with the 'struct' specifier}}
namespace n250 { void g(); void g(int); template <class T> void h(T); template <class T> concept C = true; template <class T> int v; struct S { void g(); template <class T> void h(T); struct I; }; template <class T> struct Q {}; template <class T> void f(int Q) { struct Q<T> x; } template void f<int>(int); } // expected-error {{explicit specialization of non-template struct 'Q'}} // expected-error {{template 'Q' cannot be referenced with the 'struct' specifier}}

// A block or a friend declares the function or variable of the namespace.
void o1() {
  extern int o2;
  void o3();
  extern int o4;
}
static int o2; // expected-error {{static declaration of 'o2' follows non-static declaration}}
static void o3() {} // expected-error {{static declaration of 'o3' follows non-static declaration}}
int o4;
struct O { friend int o5(); friend int o6(); };
static int o5() { return 1; } // expected-error {{static declaration of 'o5' follows non-static declaration}}
int o6() { return 1; }
template <class T> struct OT { friend void o7(T); friend void o8(T); };
static void o8(int);
OT<int> ot;
static void o7(int) {} // expected-error {{static declaration of 'o7' follows non-static declaration}}
static void o8(int) {}

struct P1 { void f(); int g(); int h(int); };
struct P2 {
  friend int P1::f(); // expected-error {{return type of out-of-line definition of 'P1::f' differs from that in the declaration}}
  friend int P1::g();
};
template <class T> struct P3 { friend int T::h(int); };
P3<P1> p3;

struct Q1 { static int a; struct I { static int b; }; void f(); };
struct Q2 : Q1 {};
int Q2::a; // expected-error {{no member named 'a' in 'Q2'}}
int Q2::I::b;
// [dcl.link]/6: functions with C language linkage are not overloaded.
extern "C" int c_overload(int);
extern "C" int c_overload(int) noexcept(false);
int c_overload(char);
extern "C" int c_overload(long); // expected-error {{conflicting types for 'c_overload'}}
extern "C" int c_overload(short) __attribute__((overloadable));
extern "C" {
static int internal(int);
static int internal(long);
struct WithFriend { friend int c_overload(WithFriend); }; // expected-error {{conflicting types for 'c_overload'}}
}

// Types that the compiler declares have no declaration in the file.
struct __int128_t {}; // expected-error {{definition of type '__int128_t' conflicts with typedef of the same name}}
typedef int __uint128_t; // expected-error {{typedef redefinition with different types ('int' vs 'unsigned __int128')}}
typedef __int128 __int128_t;

// Lookup does not find what only a friend declaration or a block declares, but another entity cannot have the name.
namespace hidden {
namespace Other { int used; struct UsedClass {}; }
struct Friends {
  friend int variable(Friends), enumerator(Friends), alias(Friends), space(Friends), class_template(Friends), used(Friends);
  friend int overloaded(Friends), same_name(Friends);
  friend struct AliasOfClass;
  friend struct ClassTemplate;
  friend struct UsedClass;
  friend struct Defined;
};
int variable; // expected-error {{redefinition of 'variable' as different kind of symbol}}
enum { enumerator }; // expected-error {{redefinition of 'enumerator'}}
using alias = int; // expected-error {{redefinition of 'alias' as different kind of symbol}}
namespace space = Other; // expected-error {{redefinition of 'space' as different kind of symbol}}
template <class T> struct class_template {}; // expected-error {{redefinition of 'class_template' as different kind of symbol}}
using Other::used; // expected-error {{target of using declaration conflicts with declaration already in scope}}
using AliasOfClass = int; // expected-error {{typedef redefinition with different types ('int' vs}}
template <class T> struct ClassTemplate {}; // expected-error {{redefinition of 'ClassTemplate' as different kind of symbol}}
using Other::UsedClass; // expected-error {{target of using declaration conflicts with declaration already in scope}}
long overloaded(long);
template <class T> int overloaded(T);
struct same_name {};
struct Defined {};
using Defined = Defined;
int block() {
  int in_block();
  extern int variable_in_block;
  return in_block() + variable_in_block;
}
int in_block; // expected-error {{redefinition of 'in_block' as different kind of symbol}}
int variable_in_block(); // expected-error {{redefinition of 'variable_in_block' as different kind of symbol}}
// A function beside the friend template of an instance.
template <class T> struct Template {
  template <class U> friend int beside_template(U) { return 1; }
};
Template<int> instance;
int beside_template(long);
} // namespace hidden

// clang only refuses the uses of such an enumerator, as ambiguous.
#ifdef __lamvil__
namespace enumerators {
namespace Other { enum E { e, in_enum }; struct S {}; int variable, function(); using Alias = int; template <class T> struct Template; }
using Other::e;
enum { e }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
using Other::variable, Other::function, Other::Alias, Other::Template;
enum { variable }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
enum { function }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
enum { Alias }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
enum { Template }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
using enum Other::E;
enum { in_enum }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
using Other::S;
enum { S };
struct Base { enum { member }; };
struct Derived : Base {
  using Base::member;
  enum { member }; // expected-error {{declaration conflicts with target of using declaration already in scope}}
};
int inner() {
  using Other::e;
  {
    enum { e = 2 };
    return e;
  }
}
} // namespace enumerators
#endif

// A brace that closes something else stands for the bracket that belongs there, if the file has too many of them.
// RUN: %S/Inputs/verify.py %s -std=c++20
int &at(int);
int array[3];
int uses() {
  int &call = at(1}; // expected-error {{expected ')'}}
  int &subscript = array[1}; // expected-error {{expected ']'}}
  call = subscript;
  return call;
}
int next = at(1) + array[2];

// RUN: %boogie /noVerify /print:- /printLambdaLifting "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// RUN: %boogie /proverLog:"%t.smt2" "%s"
// RUN: %OutputCheck --file-to-check "%t.smt2" --check-prefix=SMT "%s"

// A literal argument of a quantifier's attribute is not lifted out of a lambda, so that a weight reaches the solver as
// it is written.  Any other argument is lifted like the rest of the lambda: the axiom mentions only its own variables,
// and the call mentions no variable that the lambda binds.

function f(int): int;

procedure P(a: int, c: int)
{
  var s, t, u: [int]bool;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {:foo c, x + c, 4} {f(w)} f(w) > x) && a <= x);
  // CHECK-L: s := lambda#0(c, c, a);
  t := (lambda x: int :: (forall w: int :: {:foo x, c} f(w) > a) && a <= x);
  // CHECK-L: t := lambda#1(a, c, a);
  u := (lambda x: int :: (exists w: int :: {:foo x, c} f(w) > a) && a <= x);
  // CHECK-L: u := lambda#2(a, c, a);
  t := (lambda x: int :: (forall w: int :: {:foo x, c} a > 0) && a <= x);
  // CHECK-L: t := lambda#3(a > 0, c, a);
  t := (lambda x: int :: (exists w: int :: {:foo x, c} a > 0) && a <= x);
  // CHECK-L: t := lambda#4(a > 0, c, a);
  t := (lambda x: int :: (var y := a; {:foo x, c} c > 0) && a <= x);
  // CHECK-L: t := lambda#5(a, c > 0, c, a);
  assert s[a] ==> (forall w: int :: {:weight 5} {f(w)} f(w) > a);
}
// CHECK-L: {:weight 3} {:foo l#0, x + l#1, 4} { f(w) } f(w) > x)
// CHECK-NEXT-L: && l#2 <= x
// SMT: weight 3

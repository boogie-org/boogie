// RUN: %boogie /typeEncoding:p /noVerify /print:- /printLambdaLifting "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// RUN: %boogie /typeEncoding:p "%s"
// RUN: %boogie /typeEncoding:a "%s"

// An expression that mentions a type variable stays in the lambda if the type variable is bound there, and only then.

type L _;
type M _ _;
function nil<A>(): L A;
function len<A>(L A): int;
function none<A, B>(): M A B;
function size<A, B>(M A B): int;
function f(int): int;

procedure P<T>(a: int, b: int, z: T)
{
  var s: <A>[A]bool;
  var t: [int]bool;
  // the second of two type arguments
  s := (lambda<A> x: A :: size(none(): M int A) == a);
  // CHECK-L: s := lambda#0(a);
  // inside a type argument
  s := (lambda<A> x: A :: len(nil(): L [int]A) == a && len(nil(): L (L A)) == b);
  // CHECK-L: s := lambda#1(a, b);
  // only in the type of a bound variable
  s := (lambda<A> x: A :: (exists y: A :: a > 0) && b > 0);
  // CHECK-L: s := lambda#2(a > 0, b > 0);
  s := (lambda<A> x: A :: (forall y: [int]A :: b > 0) && a > 0);
  // CHECK-L: s := lambda#3(b > 0, a > 0);
  // only in an attribute
  s := (lambda<A> x: A :: (forall w: int :: {:foo len(nil(): L A), a} b > 0));
  // CHECK-L: s := lambda#4(b > 0, a);
  // only in a trigger
  s := (lambda<A> x: A :: (forall w: int :: {f(w), nil(): L A} b > 0));
  // CHECK-L: s := lambda#5(b > 0);
  // bound outside of the lambda
  t := (lambda x: int :: x < len(nil(): L T) + a);
  // CHECK-L: t := lambda#6(len(nil(): L T) + a);
  s := (lambda<A> x: A :: len(nil(): L T) == len(nil(): L A));
  // CHECK-L: s := lambda#7(len(nil(): L T));
  assert (forall<A> y: A :: (lambda x: int :: x < len(nil(): L A) + b) == t) || true;
  // CHECK-L: (forall<A> y: A :: lambda#6(len(nil(): L A) + b) == t)
  // bound by a quantifier that is lifted as a whole
  t := (lambda x: int :: (forall<A> y: A :: a > 0) && x < b);
  // CHECK-L: t := lambda#9((forall<A> y: A :: a > 0), b);
  t := (lambda x: int :: (exists<A> y: A :: a > 0) && x < b);
  // CHECK-L: t := lambda#9((exists<A> y: A :: a > 0), b);
}
// CHECK-L: (exists y: A :: l#0) && l#1
// CHECK-L: {:foo len(nil(): L A), l#1} l#0)
// CHECK-L: { f(w), nil(): L A } l#0)

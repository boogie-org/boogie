// RUN: %parallel-boogie /typeEncoding:m "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %parallel-boogie /typeEncoding:p "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %parallel-boogie /typeEncoding:a "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// UNSUPPORTED: batch_mode
// Lambda lifting replaces the largest subexpressions of a lambda without bound variables by parameters.  The type
// argument of nil(): L A mentions the type variable A, so the expression must not leave the scope of A.  For each body,
// the first procedure verifies, and each assertion of the second fails.

type L _;
function nil<A>(): L A;
function mk<A>(int): L A;
function len<A>(L A): int;
function pick<A>(A, L A): int;
function g<A, B>(A, L B, int): bool;
function sum(<A>[L A]int): int;

// a call
procedure Call(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: len(nil(): L A) == 0);
  assert s[5] && !s[true];
}

procedure Call_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: len(nil(): L A) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// a call whose type argument follows from the types around it
procedure Inferred(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires pick(5, nil()) == 0 && pick(true, nil()) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: pick(x, nil()) == 0);
  assert s[5] && !s[true];
}

procedure Inferred_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires pick(5, nil()) == 0 && pick(true, nil()) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: pick(x, nil()) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// a variable next to it is still captured
procedure Captured(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires a == 0 && b == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: a <= len(nil(): L A) && len(nil(): L A) < b);
  assert s[5] && !s[true];
}

procedure Captured_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires a == 0 && b == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: a <= len(nil(): L A) && len(nil(): L A) < b);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// two type variables
procedure Two(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A, B>[A, B]bool;
  s := (lambda<A, B> x: A, y: B :: len(nil(): L A) < len(nil(): L B));
  assert s[5, true] && !s[true, 5] && !s[5, 5];
}

procedure Two_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A, B>[A, B]bool;
  s := (lambda<A, B> x: A, y: B :: len(nil(): L A) < len(nil(): L B));
  if (*) {
    assert !s[5, true];
  } else if (*) {
    assert s[true, 5];
  } else if (*) {
    assert s[5, true] == s[true, 5];
  } else {
    assert false;
  }
}

// a map select
procedure Select(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires m[nil(): L int] == 0 && m[nil(): L bool] == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: m[nil(): L A] == 0);
  assert s[5] && !s[true];
}

procedure Select_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires m[nil(): L int] == 0 && m[nil(): L bool] == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: m[nil(): L A] == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// a map store
procedure Store(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires sum(m[nil(): L int := 7]) == 0 && sum(m[nil(): L bool := 7]) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: sum(m[nil(): L A := 7]) == 0);
  assert s[5] && !s[true];
}

procedure Store_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires sum(m[nil(): L int := 7]) == 0 && sum(m[nil(): L bool := 7]) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: sum(m[nil(): L A := 7]) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// an if-then-else
procedure IfThenElse(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires p;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: len(if p then nil(): L A else mk(b)) == 0);
  assert s[5] && !s[true];
}

procedure IfThenElse_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires p;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: len(if p then nil(): L A else mk(b)) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// a let expression
procedure Let(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: (var l := nil(): L A; len(l)) == 0);
  assert s[5] && !s[true];
}

procedure Let_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: (var l := nil(): L A; len(l)) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// a lambda in a lambda
procedure Lambda(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A][int]bool;
  s := (lambda<A> x: A :: (lambda i: int :: i == len(nil(): L A)));
  assert s[5][0] && s[true][1] && !s[true][0];
}

procedure Lambda_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A][int]bool;
  s := (lambda<A> x: A :: (lambda i: int :: i == len(nil(): L A)));
  if (*) {
    assert !s[5][0];
  } else if (*) {
    assert s[true][0];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// the type variable of a quantifier in the lambda
procedure Forall(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires (forall<A> w: A :: g(w, nil(): L A, a));
  requires (forall<A> l: L A :: !g(5, l, a) || !g(true, l, a));
  requires !(forall<A> w: A :: g(w, nil(): L A, b));
{
  var s: [int]bool;
  s := (lambda x: int :: (forall<A> w: A :: g(w, nil(): L A, x)));
  assert s[a] && !s[b];
}

procedure Forall_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires (forall<A> w: A :: g(w, nil(): L A, a));
  requires (forall<A> l: L A :: !g(5, l, a) || !g(true, l, a));
  requires !(forall<A> w: A :: g(w, nil(): L A, b));
{
  var s: [int]bool;
  s := (lambda x: int :: (forall<A> w: A :: g(w, nil(): L A, x)));
  if (*) {
    assert !s[a];
  } else if (*) {
    assert s[b];
  } else if (*) {
    assert s[a] == s[b];
  } else {
    assert false;
  }
}

// the same for an existential quantifier
procedure Exists(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires g(5, nil(): L int, a);
  requires (forall<A> w: A :: !g(w, nil(): L A, b));
  requires (forall<A> l: L A :: !g(5, l, a) || !g(true, l, a));
{
  var s: [int]bool;
  s := (lambda x: int :: (exists<A> w: A :: g(w, nil(): L A, x)));
  assert s[a] && !s[b];
}

procedure Exists_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
  requires g(5, nil(): L int, a);
  requires (forall<A> w: A :: !g(w, nil(): L A, b));
  requires (forall<A> l: L A :: !g(5, l, a) || !g(true, l, a));
{
  var s: [int]bool;
  s := (lambda x: int :: (exists<A> w: A :: g(w, nil(): L A, x)));
  if (*) {
    assert !s[a];
  } else if (*) {
    assert s[b];
  } else if (*) {
    assert s[a] == s[b];
  } else {
    assert false;
  }
}

// a quantifier that mentions the type variable only in the type of its bound variable
procedure Dummy(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: (exists y: A :: true) && len(nil(): L A) == 0);
  assert s[5] && !s[true];
}

procedure Dummy_Fails(a: int, b: int, p: bool, m: <A>[L A]int)
  requires len(nil(): L int) == 0 && len(nil(): L bool) == 1;
{
  var s: <A>[A]bool;
  s := (lambda<A> x: A :: (exists y: A :: true) && len(nil(): L A) == 0);
  if (*) {
    assert !s[5];
  } else if (*) {
    assert s[true];
  } else if (*) {
    assert s[5] == s[true];
  } else {
    assert false;
  }
}

// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// UNSUPPORTED: batch_mode
// Lambda lifting replaces the largest subexpressions of a lambda without bound variables by parameters.  Each body
// below ends in "a <= x && x <= b", so a hole too few or too many before it shifts the values of a and b, or leaves the
// variables themselves in the axiom.  The set holds 0 and 1, and neither -1 nor 2: for each body, the first procedure
// verifies, and each assertion of the second fails.

function f(int): int;
function g(int, int): int;
axiom (forall x: int :: {f(x)} f(x) == 5);
var m: int;

// a literal attribute argument
procedure Forall(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Forall_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure Exists(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {:weight 3} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Exists_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {:weight 3} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure Let(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo 3} y == x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Let_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo 3} y == x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// the inner quantifier's attributes come before the outer one's
procedure Nested(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {f(w)} f(w) > x && (exists v: int :: {:weight 4} {f(v)} f(v) > x + c - c)) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Nested_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {f(w)} f(w) > x && (exists v: int :: {:weight 4} {f(v)} f(v) > x + c - c)) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// several triggers, which mention captured variables
procedure Triggers(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {g(w, a), f(w)} {g(w, c)} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Triggers_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {g(w, a), f(w)} {g(w, c)} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// several attributes, with several arguments
procedure Attributes(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {:foo 4, "s", 5} {:bar true} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Attributes_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:weight 3} {:foo 4, "s", 5} {:bar true} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// attribute arguments that mention captured variables, before a trigger that does
procedure Captured(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo c} {:bar c + 1, 2} {g(w, a), f(w)} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Captured_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo c} {:bar c + 1, 2} {g(w, a), f(w)} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure CapturedExists(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {:foo c} {:weight 3} {g(w, a), f(w)} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure CapturedExists_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {:foo c} {:weight 3} {g(w, a), f(w)} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure CapturedLet(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo c} {:bar 2, c} y == x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure CapturedLet_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo c} {:bar 2, c} y == x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// attribute arguments that mention bound variables, alone and with captured ones
procedure Bound(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo w} {:bar x + c, 3} {:baz w + c} {f(w)} f(w) > x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Bound_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo w} {:bar x + c, 3} {:baz w + c} {f(w)} f(w) > x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure BoundLet(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo y} {:bar x + c, 3} y == x) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure BoundLet_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := x; {:foo y} {:bar x + c, 3} y == x) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// only the attribute mentions the lambda's variable
procedure BoundOnlyInAttribute(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo x, c} a == 0) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure BoundOnlyInAttribute_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo x, c} a == 0) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure BoundOnlyInLetAttribute(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := a; {:foo x, c} true) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure BoundOnlyInLetAttribute_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (var y := a; {:foo x, c} true) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// old expressions
procedure Old(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo old(m)} {:weight 3} {g(w, old(m))} f(w) > x) && old(m) == m && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure Old_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo old(m)} {:weight 3} {g(w, old(m))} f(w) > x) && old(m) == m && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// an inner lambda in an attribute and in a body
procedure NestedLambda(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo (lambda z: int :: z + c)[1]} {:weight 3} {f(w)} (lambda z: int :: (forall v: int :: {:weight 4} {f(v)} f(v) > z) && a <= z)[x]) && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure NestedLambda_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {:foo (lambda z: int :: z + c)[1]} {:weight 3} {f(w)} (lambda z: int :: (forall v: int :: {:weight 4} {f(v)} f(v) > z) && a <= z)[x]) && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

// no attribute, but a captured variable that is only in the trigger: here p is a hole twice
procedure NoAttribute(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {g(w, c)} p) && p && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure NoAttribute_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (forall w: int :: {g(w, c)} p) && p && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

procedure NoAttributeExists(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {g(w, c)} p) && p && a <= x && x <= b);
  assert s[0] && s[1] && !s[-1] && !s[2];
}

procedure NoAttributeExists_Fails(c: int, p: bool)
  requires c == 7 && p && f(0) == 5;
{
  var s: [int]bool;
  var a, b: int;
  a, b := 0, 1;
  s := (lambda x: int :: (exists w: int :: {g(w, c)} p) && p && a <= x && x <= b);
  if (*) {
    assert !s[0];
  } else if (*) {
    assert s[2];
  } else {
    assert false;
  }
}

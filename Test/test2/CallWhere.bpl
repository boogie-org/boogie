// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The where clause of an out-parameter holds after the call.  It must not be assumed
// before the call's precondition is checked, or about the state before the call.

procedure Empty(x: int) returns (r: int where false);
  requires x == 7;

procedure PreconditionIsChecked()
{
  var r: int;
  call r := Empty(3);  // error
}

procedure DoesNotReturn() returns (r: int)
{
  call r := Empty(7);
  assert false;  // verifies: the call does not return
}

var g: int;

procedure SetG() returns (r: int where r == g);
  modifies g;

procedure EntryState()
  modifies g;
{
  var r: int;
  call r := SetG();
  assert r == g;  // verifies because of the where clause
  assert r == old(g);  // error
}

procedure Positive() returns (r: int where g > 0);
  modifies g;

procedure NothingAboutEntry()
  modifies g;
{
  var r: int;
  call r := Positive();
  assert g > 0;  // verifies because of the where clause
  assert old(g) > 0;  // error
}

procedure NothingAboutCurrentState()
  modifies g;
{
  var r: int;
  g := -1;
  call r := Positive();
  assert g > 0;  // verifies because of the where clause
  assert false;  // error
}

procedure Pair() returns (a: int where a < b, b: int where b < 10);

procedure SeveralOuts()
{
  var a, b: int;
  call a, b := Pair();
  assert a < 9;  // verifies because of both where clauses
  assert a < 8;  // error
}

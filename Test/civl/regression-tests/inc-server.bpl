// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// ###########################################################################
// Linear permissions

function {:inline} perm (p : One int) : bool
{ p->val == 0 }

// ###########################################################################
// Global shared variables

var {:layer 7,11} x : int;
var {:layer 7,11} y : int;

// ###########################################################################
// Main

yield procedure {:layer 11} main ({:linear_in} p : One int)
requires call Yield_9(p);
{
  async call {:sync} Server_Inc(p);
}

// ###########################################################################
// Event Handlers

left action {:layer 10,11} inc_x_high_atomic ({:linear_in} p : One int)
modifies x;
{ x := x + 1; }

yield procedure {:layer 10} Server_Inc ({:linear_in} p : One int)
refines inc_x_high_atomic;
requires call Yield_9(p);
{
  async call {:sync} AsyncInc(p);
}

yield procedure {:layer 9} AsyncInc ({:linear_in} p : One int)
refines inc_x_high_atomic;
requires call Yield_9(p);
{
  call inc_x_perm(p);
  async call {:sync} Client_IncDone(p);
}

yield invariant {:layer 9} Yield_9({:linear} p : One int);
preserves perm(p) && x == y;

// ###########################################################################
// Abstracted low-level atomic actions (i.e., enriched with permissions)

atomic action {:layer 9} inc_x_perm_atomic ({:linear} p : One int)
modifies x;

asserts perm(p);
{  x := x + 1; }

left action {:layer 9} Client_IncDone_atomic ({:linear_in} p : One int)

asserts perm(p) && x == y + 1;
{  }

yield procedure {:layer 8} inc_x_perm ({:linear} p : One int)
refines inc_x_perm_atomic;
{
  call inc_x();
}

yield procedure {:layer 8} Client_IncDone ({:linear_in} p : One int)
refines Client_IncDone_atomic;
{
  call Assertion();
}

// ###########################################################################
// Low-level atomic actions

atomic action {:layer 8} inc_x_atomic ()
modifies x;
{ x := x + 1; }

atomic action {:layer 8} Assertion_atomic ()

asserts x == y + 1;
{  }

yield procedure {:layer 7} inc_x ();
refines inc_x_atomic;

yield procedure {:layer 7} Assertion ();
refines Assertion_atomic;

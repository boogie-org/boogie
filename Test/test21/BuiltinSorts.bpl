// RUN: %parallel-boogie -typeEncoding:p "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %parallel-boogie -typeEncoding:a "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %parallel-boogie -typeEncoding:m "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// This program is polymorphic: Boogie verifies a monomorphic one with :m whatever -typeEncoding says

type {:builtin "Array"} Array _ _;
function {:builtin "store"} Put(a: Array int bool, i: int, v: bool) : Array int bool;
function {:builtin "select"} Has(a: Array int bool, i: int) : bool;
function {:builtin "MapConst"} Constant(b: bool) : Array int bool;
function {:builtin "MapOr"} Union(a: Array int bool, b: Array int bool) : Array int bool;
function Id<T>(x: T) : T { x }

procedure ArrayOperations(a: Array int bool, x: int, y: int)
{
  assert Has(Id(Put(a, x, true)), x);
  assert Has(Union(a, Constant(true)), y);
}

// F tells these types apart, even those that share a sort, so the precondition is satisfiable
type {:builtin "(Array Int Bool)"} IntSet;
type Elem;
type Elem2;
function {:builtin "(as const (Array Int Bool))"} NoInts(b: bool) : IntSet;
function {:builtin "MapConst"} NoElems(b: bool) : Array Elem bool;
function {:builtin "MapConst"} NoElems2(b: bool) : Array Elem2 bool;
function F<T>(x: T) : int;

procedure DifferentTypes()
  requires F(NoInts(false)) == 0 && F(Constant(false)) == 1 && F(NoElems(false)) == 2 && F(NoElems2(false)) == 3;
{
  assert false;  // error
}

// Under :p and :a, a builtin type with a type variable among its arguments is U
function Card<T>(a: Array T bool) : int;

procedure TypeVariableArguments(a: Array int bool)
  requires Card(a) == 1;
{
  assert Card(a) == 1;
}

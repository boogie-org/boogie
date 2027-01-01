// RUN: %parallel-boogie -useArrayAxioms -mv:"%t.model" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type {:builtin "Seq"} Seq _;

procedure P(m: [int](Seq int), s: Seq int)
{
  assert m[0] == s;  // error
}

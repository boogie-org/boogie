// RUN: %parallel-boogie -typeEncoding:p "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type Elem;
function G<T>(i: int, x: T) : T;
function P(e: Elem) : bool { true }

procedure IntParameterFirst(e: Elem)
{
  assert P(G(0, e));
}

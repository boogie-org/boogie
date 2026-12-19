// RUN: %parallel-boogie /typeEncoding:m "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

function Flag(): bool;

pure procedure P(x: int where false);
  ensures Flag();

pure procedure PReq(x: int);
  requires false;
  ensures Flag();

procedure Main();

implementation Main()
{
  call forall P;
  call forall PReq;
  assert Flag();
}

// RUN: %parallel-boogie /typeEncoding:m "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

function Is<T>(x: T, y: T): bool;
function Ground(): bool;

pure procedure P<T>(x: T, y: T);
  requires x == y;
  free ensures Is(x, y);

pure procedure P0();
  ensures Ground();

procedure Main();

implementation Main()
{
  call forall P;
  assert Is(1, 1);
  assert Is(false, false);

  call forall P0;
  assert Ground();
}

procedure Generic<T>(x: T);

implementation Generic<T>(x: T)
{
  call forall P;
  assert Is(x, x);
}

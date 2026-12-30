// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The unreachable assertion is the only mention of layer 1 besides the call, so the call's assertion is checked at
// layer 1 only if the layers are collected before the pruning removes the unreachable assertion.

pure action A(x: int)
asserts x == 0;
{
}

yield procedure {:layer 2} Y(x: int)
{
  call {:layer 1} A(x);
  if (*) {
    assume false;
    if (*) {
      assert {:layer 1} true;
    }
  }
}

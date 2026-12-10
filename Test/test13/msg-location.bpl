// RUN: %boogie /vcsSplitOnEveryAssert /showBplErrorLocation "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %boogie /vcsSplitOnEveryAssert /showBplErrorLocation /errorTrace:0 "%s" > "%t"
// RUN: %diff "%s.notrace.expect" "%t"
// RUN: %boogie /vcsSplitOnEveryAssert /forceBplErrors /showBplErrorLocation "%s" > "%t"
// RUN: %diff "%s.force.expect" "%t"
// RUN: %boogie /vcsSplitOnEveryAssert "%s" > "%t"
// RUN: %diff "%s.default.expect" "%t"

procedure Assertions(x: bool)
{
  if (x) {
    assert {:msg "shared message"} false;
  } else {
    assert {:msg "shared message"} false;
  }
}

procedure Callee()
  requires {:msg "precondition message"} false;
{
  assume false;
}

procedure Caller()
{
  call Callee();
}

procedure Postcondition()
  ensures {:msg "postcondition message"} false;
{
  return;
}

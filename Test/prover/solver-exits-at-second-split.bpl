// An error that one split found is reported even though the solver exits at another, and -xml records that split and
// counts it in the implementation's resource count.
// RUN: %boogie /vcsSplitOnEveryAssert /proverOpt:PROVER_PATH=exits-at-second-split.sh -xml:"%t.xml" "%s" | %OutputCheck "%s"
// RUN: grep 'outcome="invalid"' "%t.xml"
// RUN: grep 'resourceCount="[1-9][0-9]*" outcome="solverexception"' "%t.xml"
// CHECK-L: solver-exits-at-second-split.bpl(10,3): Error: this assertion could not be proved
// CHECK-L: Boogie program verifier finished with 0 verified, 1 error, 1 solver exceptions

procedure P(x: int) {
  assert x > 0;
  assert x == x;
}

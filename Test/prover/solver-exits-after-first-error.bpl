// An error that a check found is reported even though the solver exits as Boogie looks for another.
// RUN: %boogie /proverOpt:PROVER_PATH=exits-at-second-check-sat.sh "%s" | %OutputCheck "%s"
// CHECK-L: solver-exits-after-first-error.bpl(10,3): Error: this assertion could not be proved
// CHECK-L: Boogie program verifier finished with 0 verified, 1 error, 1 solver exceptions

// Batch mode looks for one error per check.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x > 0;
}

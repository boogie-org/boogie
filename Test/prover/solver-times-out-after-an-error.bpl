// An error that the solver finds before its hard time limit runs out is reported, although the limit runs out while
// the solver looks for another.
// RUN: %boogie /proverOpt:PROVER_PATH=times-out-at-second-check.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Boogie program verifier finished with 0 verified, 1 error

// Batch mode looks for one error only.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x > 0;
}

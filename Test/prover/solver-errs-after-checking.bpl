// RUN: %boogie /restartProver /proverOpt:PROVER_PATH=errs-after-checking.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Boogie program verifier finished with 3 verified, 0 errors

// Each procedure is checked by a new solver, so the errors of earlier solvers must not affect it.
// There are three, since the first solver's late error usually arrives before Q's restart clears the error flag.

procedure P() {
  assert true;
}

procedure Q() {
  assert true;
}

procedure R() {
  assert true;
}

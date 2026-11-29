// A check that does not begin within its time limit used to end the run with an unhandled TimeoutException,
// because StartCheck's limit covers Reset's ping and nothing caught it running out. A ping is answered in
// milliseconds by a working solver, so reaching this needs only a small /timeLimit on a loaded machine.
// RUN: %boogie /timeLimit:1 /proverOpt:PROVER_PATH=slow-to-answer-a-ping.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Verification of 'P' timed out after 1 seconds
// CHECK-L: Boogie program verifier finished with 0 verified, 0 errors, 1 time out

// Batch mode sends no ping, so its reset cannot be slow to answer one.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x == x;
}

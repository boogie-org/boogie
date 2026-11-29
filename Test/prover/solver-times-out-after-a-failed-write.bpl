// A solver whose `timeout` arrives only after Boogie's write to it has failed still gives the check a timeout.
// RUN: %boogie /proverOpt:PROVER_PATH=times-out-after-closing-input.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Boogie program verifier finished with 0 verified, 1 error

// Batch mode sends no ping.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x == x;
}

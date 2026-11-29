// RUN: ! %parallel-boogie /proverOpt:PROVER_PATH=/usr/bin/false "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Advisory: P SKIPPED: Prover exited with code 1.
// CHECK: exitcode.bpl\(7,11\): Verification encountered solver exception \(P\)
// CHECK: Boogie program verifier finished with 0 verified, 0 errors, 1 solver exceptions

procedure P(x: int, y: int) {
  assert x*y == y*x;
}

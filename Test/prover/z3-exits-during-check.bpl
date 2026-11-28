// A check during which z3 runs out of its hard time limit times out.
// RUN: %boogie /proverOpt:C:"-T:1" /trace "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: .*solver resource count: -1, 1 proof obligation\]  error
// CHECK-L: Boogie program verifier finished with 0 verified, 2 errors

// z3 decides neither assertion before its hard time limit of a second makes it exit.
procedure Cubes1(x: int, y: int, z: int) {
  assume x > 1 && y > 1 && z > 1;
  assert x * x * x + y * y * y != z * z * z;
}

// Checked only if the check above gives up its place in the checker pool.
procedure Cubes2(x: int, y: int, z: int) {
  assume x > 1 && y > 1 && z > 1;
  assert x * x * x + y * y * y != z * z * z;
}

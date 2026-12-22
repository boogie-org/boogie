// Q's assertion must fail although explaining b1's removal times out. Only that explanation's relaxation check
// assumes both b0 and !b2, so only it must refute the multiplication, which z3 cannot do in time (2^61 - 1 is prime).
// RUN: mkdir -p "%t.dir" && cd "%t.dir" && %parallel-boogie -contractInfer -explainHoudini -timeLimit:1 "%s" > "%t"
// RUN: grep -F "b1 -> TimeOut" "%t.dir/explainHoudini.dot"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Boogie program verifier finished with 1 verified, 1 error

// Houdini is very interactive and doesn't work with batch mode
// UNSUPPORTED: batch_mode

const {:existential true} b0: bool;
const {:existential true} b1: bool;
const {:existential true} b2: bool;

function {:bvbuiltin "bvmul"} mul(bv64, bv64) returns (bv64);

procedure P(x: bv32, y: bv32)
  requires b0 ==> !b2 && mul(0bv32 ++ x, 0bv32 ++ y) == 2305843009213693951bv64;
  ensures b1 ==> false;
  ensures b2 ==> true;
{
}

procedure Q()
{
  call P(0bv32, 0bv32);
  assert false;
}

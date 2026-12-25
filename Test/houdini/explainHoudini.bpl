// Q refutes b0, b1 and b3, but P needs only b1, or b3's false precondition, to establish b2. /explainHoudini draws
// just two edges: one blaming b2's removal on b1's, and a dotted one to b3, since a false precondition proves anything.
// RUN: rm -rf "%t" && mkdir "%t" && cd "%t" && %parallel-boogie -contractInfer -explainHoudini "%s"
// RUN: %OutputCheck --file-to-check "%t/explainHoudini.dot" "%s"
// CHECK-NOT-L: ->
// CHECK-L: b2 -> b1 [ label = "P" color=red ];
// CHECK-NEXT-L: b2 -> b3 [ label = "P" color=blue style=dotted ];
// CHECK-NOT-L: ->

// Houdini is very interactive and doesn't work with batch mode
// UNSUPPORTED: batch_mode

const {:existential true} b0: bool;
const {:existential true} b1: bool;
const {:existential true} b2: bool;
const {:existential true} b3: bool;

procedure P(x: int, y: int)
  requires b0 ==> y > 0;
  requires b1 ==> x > 0;
  requires b3 ==> false;
  ensures b2 ==> x > 0;
{
}

procedure Q()
{
  call P(0, 0);
}

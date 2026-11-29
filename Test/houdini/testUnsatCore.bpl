// RUN: %parallel-boogie -contractInfer -printAssignment -useUnsatCoreForContractInfer "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: rm -rf "%t.dir" && mkdir "%t.dir" && cd "%t.dir" && %parallel-boogie -contractInfer -printAssignment -useUnsatCoreForContractInfer -explainHoudini "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Houdini is very interactive and doesn't work with batch mode
// UNSUPPORTED: batch_mode

// Example to exercise the unsatcore to optimize houdini

procedure foo(x:int, y:int, z:int)
//requires
requires br0 ==> x == 1; 
requires br1 ==> y == 1; 
requires br2 ==> z == 1; 
//ensures
ensures  be0 ==> x == 1;
// Removed only if foo's unsat core contains br1, which bar refutes
ensures  be1 ==> y == 1;
{
   
}

procedure bar()
{
   call foo(1, 2, 3);

}

const {:existential true} br0: bool;
const {:existential true} br1: bool;
const {:existential true} br2: bool;
const {:existential true} be0: bool;
const {:existential true} be1: bool;

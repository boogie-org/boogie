// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

yield procedure {:layer 1} P(arr: [int]int, i: int)
requires {:layer 1} (forall x: int :: arr[x] == 1);
{
    call foo(arr, i);
}

atomic action {:layer 1} FOO(arr: [int]int, i: int)
asserts (forall x: int :: arr[x] == 1);
{
    var x: int;
    x := i;
    havoc x;

}

yield procedure {:layer 0} foo(arr: [int]int, i: int);
refines FOO;

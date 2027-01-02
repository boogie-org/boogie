// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Tree and Forest depend on each other, Forest on Tree only through a type argument of a builtin type
type {:builtin "Array"} Array _ _;
datatype Tree { Node(children: Forest) }
datatype Forest { Empty(), Trees(trees: Array int Tree) }

procedure P(f: Forest)
{
}

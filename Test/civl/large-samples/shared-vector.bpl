// RUN: %parallel-boogie -timeLimit:0 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

////////////////////////////////////////////////////////////////////////////////
// Shared integer array implementation

var {:layer 2, 3} IntArrayPool: Map (One Loc) (Vec int);

datatype IntArray {
  IntArray(
    mutexes: Map int (One Loc),
    values: Map int (Cell Loc int)
  )
}

var {:layer 0, 2} {:linear} IntArrayPoolLow: Map (One Loc) IntArray;

yield invariant {:layer 2} IntArrayDom();
preserves IntArrayPool->dom == IntArrayPoolLow->dom;

yield invariant {:layer 2} Yield(loc_iv: Loc);
preserves Map_Contains(IntArrayPoolLow, One(loc_iv));
preserves
  (var intvec_low, intvec_high := Map_At(IntArrayPoolLow, One(loc_iv)), Map_At(IntArrayPool, One(loc_iv));
    intvec_low->mutexes->dom == intvec_low->values->dom &&
    intvec_low->mutexes->dom == (lambda i: int :: 0 <= i && i < Vec_Len(intvec_high)) &&
    (forall j: int:: 0 <= j && j < Vec_Len(intvec_high) ==> Map_Contains(MutexPool, Map_At(intvec_low->mutexes, j)->val)) &&
    (forall j: int:: 0 <= j && j < Vec_Len(intvec_high) ==> Map_At(intvec_low->values, j)->val == Vec_Nth(intvec_high, j)));

atomic action {:layer 3} Atomic_IntArray_Alloc(v: Vec int) returns (loc_iv: Loc)
modifies IntArrayPool;
{
  var one_loc_iv: One Loc;
  call one_loc_iv := Loc_New();
  loc_iv := one_loc_iv->val;
  assume !Map_Contains(IntArrayPool, One(loc_iv));
  IntArrayPool := Map_Update(IntArrayPool, One(loc_iv), v);
}
yield procedure {:layer 2} IntArray_Alloc(v: Vec int) returns (loc_iv: Loc)
refines Atomic_IntArray_Alloc;
ensures call Yield(loc_iv);
preserves call IntArrayDom();
{
  var one_loc_mutex: One Loc;
  var cell_int: Cell Loc int;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);
  var intvec: IntArray;
  var i: int;
  var one_loc_i: One Loc;
  var one_loc_iv: One Loc;
  var {:layer 2} OldMutexPool: Map Loc Mutex;

  call mutexes := Map_MakeEmpty();
  call values := Map_MakeEmpty();

  call {:layer 2} OldMutexPool := Copy(MutexPool);
  i := 0;
  while (i < Vec_Len(v))
  invariant {:layer 2} 0 <= i && i <= Vec_Len(v);
  invariant {:layer 2} mutexes->dom == values->dom;
  invariant {:layer 2} mutexes->dom == (lambda j: int :: 0 <= j && j < i);
  invariant {:layer 2} (forall j: int:: 0 <= j && j < i ==> Map_Contains(MutexPool, Map_At(mutexes, j)->val));
  invariant {:layer 2} (forall j: int:: 0 <= j && j < i ==> Map_At(values, j)->val == Vec_Nth(v, j));
  invariant {:layer 2} Set_IsSubset(OldMutexPool->dom, MutexPool->dom);
  {
    call one_loc_mutex := Mutex_Alloc();
    call Map_Put(mutexes, i, one_loc_mutex);
    call one_loc_i := Loc_New();
    cell_int := Cell(one_loc_i, Vec_Nth(v, i));
    call Map_Put(values, i, cell_int);
    i := i + 1;
  }

  intvec := IntArray(mutexes, values);
  call one_loc_iv := Loc_New();
  loc_iv := one_loc_iv->val;
  call AddIntArrayToPool(one_loc_iv, intvec);
  call {:layer 2} IntArrayPool := Copy(Map_Update(IntArrayPool, one_loc_iv, v));
}

atomic action {:layer 3} Atomic_IntArray_Read({:linear} tid: One Tid, loc_iv: Loc, i: int) returns (v: int)

asserts Map_Contains(IntArrayPool, One(loc_iv));
asserts Vec_Contains(Map_At(IntArrayPool, One(loc_iv)), i);
{
  var vec: Vec int;

  vec := Map_At(IntArrayPool, One(loc_iv));

  v := Vec_Nth(vec, i);
}
yield procedure {:layer 2} IntArray_Read({:linear} tid: One Tid, loc_iv: Loc, i: int) returns (v: int)
refines Atomic_IntArray_Read;
preserves call IntArrayDom();
preserves call Yield(loc_iv);
{
  var loc_mutex: Loc;
  var cell_int: Cell Loc int;
  var one_loc_int: One Loc;

  call loc_mutex := GetLocMutex(loc_iv, i);
  call Mutex_Acquire(tid, loc_mutex);
  call cell_int := Locked_GetOwnedLocInt(tid, loc_iv, i);
  Cell(one_loc_int, v) := cell_int;
  cell_int := Cell(one_loc_int, v);
  call Locked_PutOwnedLocInt(tid, loc_iv, i, cell_int);
  call Mutex_Release(tid, loc_mutex);
}

atomic action {:layer 3} Atomic_IntArray_Write({:linear} tid: One Tid, loc_iv: Loc, i: int, v: int)
modifies IntArrayPool;

asserts Map_Contains(IntArrayPool, One(loc_iv));
asserts Vec_Contains(Map_At(IntArrayPool, One(loc_iv)), i);
{
  var vec: Vec int;

  vec := Map_At(IntArrayPool, One(loc_iv));

  vec := Vec_Update(vec, i, v);
  IntArrayPool := Map_Update(IntArrayPool, One(loc_iv), vec);
}
yield procedure {:layer 2} IntArray_Write({:linear} tid: One Tid, loc_iv: Loc, i: int, v: int)
refines Atomic_IntArray_Write;
preserves call IntArrayDom();
preserves call Yield(loc_iv);
{
  var loc_mutex: Loc;
  var cell_int: Cell Loc int;
  var one_loc_int: One Loc;
  var v': int;

  call loc_mutex := GetLocMutex(loc_iv, i);
  call Mutex_Acquire(tid, loc_mutex);
  call cell_int := Locked_GetOwnedLocInt(tid, loc_iv, i);
  Cell(one_loc_int, v') := cell_int;
  cell_int := Cell(one_loc_int, v);
  call Locked_PutOwnedLocInt(tid, loc_iv, i, cell_int);
  call Mutex_Release(tid, loc_mutex);
  call {:layer 2} IntArrayPool := Copy(Map_Update(IntArrayPool, One(loc_iv), Vec_Update(Map_At(IntArrayPool, One(loc_iv)), i, v)));
}

atomic action {:layer 3} Atomic_IntArray_Swap({:linear} tid: One Tid, loc_iv: Loc, i: int, j: int)
modifies IntArrayPool;

asserts Map_Contains(IntArrayPool, One(loc_iv));
asserts Vec_Contains(Map_At(IntArrayPool, One(loc_iv)), i) &&
  Vec_Contains(Map_At(IntArrayPool, One(loc_iv)), j);
{
  var vec: Vec int;

  vec := Map_At(IntArrayPool, One(loc_iv));

  vec := Vec_Swap(vec, i, j);
  IntArrayPool := Map_Update(IntArrayPool, One(loc_iv), vec);
}
yield procedure {:layer 2} IntArray_Swap({:linear} tid: One Tid, loc_iv: Loc, i: int, j: int)
refines Atomic_IntArray_Swap;
preserves call IntArrayDom();
preserves call Yield(loc_iv);
{
  var i': int;
  var j': int;

  if (i == j) {
    return;
  }

  call {:layer 2} Assert(Map_Contains(IntArrayPool, One(loc_iv)));
  call {:layer 2} Assert((var vec := Map_At(IntArrayPool, One(loc_iv)); Vec_Contains(vec, i) && Vec_Contains(vec, j)));

  // deadlock avoidance
  if (i < j) {
    i', j' := i, j;
  } else {
    i', j' := j, i;
  }

  call IntArray_Swap_Helper(tid, loc_iv, i', j');
  call {:layer 2} IntArrayPool := Copy(Map_Update(IntArrayPool, One(loc_iv), Vec_Swap(Map_At(IntArrayPool, One(loc_iv)), i', j')));
}

yield atomic procedure {:layer 2} IntArray_Swap_Helper({:linear} tid: One Tid, loc_iv: Loc, i: int, j: int)
requires {:layer 2} i < j;
requires {:layer 2} Map_Contains(IntArrayPoolLow, One(loc_iv));
requires {:layer 2}
  (var intArray := Map_At(IntArrayPoolLow, One(loc_iv));
    (var mutexes, values := intArray->mutexes, intArray->values;
      Map_Contains(mutexes, i) && Map_Contains(mutexes, j) && Map_Contains(values, i) && Map_Contains(values, j) &&
      Map_Contains(MutexPool, Map_At(mutexes, i)->val) && Map_Contains(MutexPool, Map_At(mutexes, j)->val)));
ensures {:layer 2}
  (var intArray := Map_At(old(IntArrayPoolLow), One(loc_iv));
    (var values := intArray->values;
      (var cell_int_i, cell_int_j := Map_At(values, i), Map_At(values, j);
        (var values' := Map_Update(Map_Update(values, i, cell_int_j), j, cell_int_i);
          IntArrayPoolLow == Map_Update(old(IntArrayPoolLow), One(loc_iv), IntArray(intArray->mutexes, values'))))));
ensures {:layer 2} MutexPool == old(MutexPool);
{
  var loc_mutex_i: Loc;
  var loc_mutex_j: Loc;
  var cell_int_i: Cell Loc int;
  var cell_int_j: Cell Loc int;

  call loc_mutex_i := GetLocMutex(loc_iv, i);
  call loc_mutex_j := GetLocMutex(loc_iv, j);
  call Mutex_Acquire(tid, loc_mutex_i);
  call Mutex_Acquire(tid, loc_mutex_j);
  call cell_int_i := Locked_GetOwnedLocInt(tid, loc_iv, i);
  call cell_int_j := Locked_GetOwnedLocInt(tid, loc_iv, j);
  call Locked_PutOwnedLocInt(tid, loc_iv, i, cell_int_j);
  call Locked_PutOwnedLocInt(tid, loc_iv, j, cell_int_i);
  call Mutex_Release(tid, loc_mutex_j);
  call Mutex_Release(tid, loc_mutex_i);
}

both action {:layer 2} Atomic_Locked_GetOwnedLocInt({:linear} tid: One Tid, loc_iv: Loc, i: int) returns ({:linear} cell_int: Cell Loc int)
modifies IntArrayPoolLow;
asserts Map_Contains(IntArrayPoolLow, One(loc_iv));
// the following gate is added over Atomic_GetOwnedLocInt
asserts (var intArray := Map_At(IntArrayPoolLow, One(loc_iv));
          (var mutexes := intArray->mutexes; Map_Contains(mutexes, i) &&
            (var mutex := Map_At(mutexes, i); Map_Contains(MutexPool, mutex->val) &&
              Map_At(MutexPool, mutex->val) == Some(tid->val))));
asserts (var intArray := Map_At(IntArrayPoolLow, One(loc_iv));
          (var values := intArray->values; Map_Contains(values, i)));
{
  var one_loc_iv: One Loc;
  var intvec: IntArray;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);

  one_loc_iv := One(loc_iv);
  call intvec := Map_Get(IntArrayPoolLow, one_loc_iv);
  IntArray(mutexes, values) := intvec;
  call cell_int := Map_Get(values, i);
  intvec := IntArray(mutexes, values);
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}
yield procedure {:layer 1} Locked_GetOwnedLocInt({:linear} tid: One Tid, loc_iv: Loc, i: int) returns ({:linear} cell_int: Cell Loc int)
refines Atomic_Locked_GetOwnedLocInt;
{
  call cell_int := GetOwnedLocInt(loc_iv, i);
}

both action {:layer 2} Atomic_Locked_PutOwnedLocInt({:linear} tid: One Tid, loc_iv: Loc, i: int, {:linear_in} cell_int: Cell Loc int)
modifies IntArrayPoolLow;
asserts Map_Contains(IntArrayPoolLow, One(loc_iv));
// the following gate is added over Atomic_PutOwnedLocInt
asserts (var intArray := Map_At(IntArrayPoolLow, One(loc_iv));
          (var mutexes := intArray->mutexes; Map_Contains(mutexes, i) &&
            (var mutex := Map_At(mutexes, i); Map_Contains(MutexPool, mutex->val) &&
              Map_At(MutexPool, mutex->val) == Some(tid->val))));
{
  var one_loc_iv: One Loc;
  var intvec: IntArray;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);

  one_loc_iv := One(loc_iv);
  call intvec := Map_Get(IntArrayPoolLow, one_loc_iv);
  IntArray(mutexes, values) := intvec;
  call Map_Put(values, i, cell_int);
  intvec := IntArray(mutexes, values);
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}
yield procedure {:layer 1} Locked_PutOwnedLocInt({:linear} tid: One Tid, loc_iv: Loc, i: int, {:linear_in} cell_int: Cell Loc int)
refines Atomic_Locked_PutOwnedLocInt;
{
  call PutOwnedLocInt(loc_iv, i, cell_int);
}

yield procedure {:layer 0} GetLocMutex(loc_iv: Loc, i: int) returns (loc_mutex: Loc);
refines right action {:layer 1, 2} _
asserts Map_Contains(IntArrayPoolLow, One(loc_iv));
asserts (var intArray := Map_At(IntArrayPoolLow, One(loc_iv)); Map_Contains(intArray->mutexes, i));
{
  var one_loc_iv: One Loc;
  var intvec: IntArray;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);
  var one_loc_mutex: One Loc;

  one_loc_iv := One(loc_iv);
  call intvec := Map_Get(IntArrayPoolLow, one_loc_iv);
  IntArray(mutexes, values) := intvec;
  call one_loc_mutex := Map_Get(mutexes, i);
  loc_mutex := one_loc_mutex->val;
  call Map_Put(mutexes, i, one_loc_mutex);
  intvec := IntArray(mutexes, values);
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}

yield procedure {:layer 0} GetOwnedLocInt(loc_iv: Loc, i: int) returns ({:linear} cell_int: Cell Loc int);
refines atomic action {:layer 1, 1} _
asserts Map_Contains(IntArrayPoolLow, One(loc_iv));
asserts (var intArray := Map_At(IntArrayPoolLow, One(loc_iv)); Map_Contains(intArray->values, i));
{
  var one_loc_iv: One Loc;
  var intvec: IntArray;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);

  one_loc_iv := One(loc_iv);
  call intvec := Map_Get(IntArrayPoolLow, one_loc_iv);
  IntArray(mutexes, values) := intvec;
  call cell_int := Map_Get(values, i);
  intvec := IntArray(mutexes, values);
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}

yield procedure {:layer 0} PutOwnedLocInt(loc_iv: Loc, i: int, {:linear_in} cell_int: Cell Loc int);
refines atomic action {:layer 1, 1} _
asserts Map_Contains(IntArrayPoolLow, One(loc_iv));
{
  var one_loc_iv: One Loc;
  var intvec: IntArray;
  var mutexes: Map int (One Loc);
  var values: Map int (Cell Loc int);

  one_loc_iv := One(loc_iv);
  call intvec := Map_Get(IntArrayPoolLow, one_loc_iv);
  IntArray(mutexes, values) := intvec;
  call Map_Put(values, i, cell_int);
  intvec := IntArray(mutexes, values);
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}

yield procedure {:layer 0} AddIntArrayToPool({:linear_in} one_loc_iv: One Loc, {:linear_in} intvec: IntArray);
refines atomic action {:layer 1, 2} _
{
  call Map_Put(IntArrayPoolLow, one_loc_iv, intvec);
}

type Tid;
type Mutex = Option Tid;
var {:layer 0, 2} MutexPool: Map Loc Mutex;

yield procedure {:layer 0} Mutex_Alloc() returns ({:linear} one_loc_l: One Loc);
refines right action {:layer 1, 2} _
{
  call one_loc_l := Loc_New();
  assume !Map_Contains(MutexPool, one_loc_l->val);
  MutexPool := Map_Update(MutexPool, one_loc_l->val, None());
}

yield procedure {:layer 0} Mutex_Acquire({:linear} tid: One Tid, loc_l: Loc);
refines right action {:layer 1, 2} _

asserts Map_Contains(MutexPool, loc_l);
{

  assume Map_At(MutexPool, loc_l) == None();
  MutexPool := Map_Update(MutexPool, loc_l, Some(tid->val));
}

yield procedure {:layer 0} Mutex_Release({:linear} tid: One Tid, loc_l: Loc);
refines left action {:layer 1, 2} _

asserts Map_Contains(MutexPool, loc_l);
asserts Map_At(MutexPool, loc_l) == Some(tid->val);
{


  MutexPool := Map_Update(MutexPool, loc_l, None());
}

// RUN: %parallel-boogie -lib:base -lib:set_size -vcsSplitOnEveryAssert -timeLimit:120 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

const n: int;
axiom n >= 1;

type Val = int;
type Pid = int;

datatype Permission {
  Broadcast(i: int),
  Collect(i: int)
}

function {:inline} IsPid(i: int): bool { 1 <= i && i <= n }

function {:inline} AllPids(): [int]bool { (lambda i: int:: IsPid(i)) }

pure procedure Lemma_AllPids();
ensures Set_Size(AllPids()) == n;

pure procedure Lemma_Add<T>(a: [T]bool, t: T)
requires !Set_Contains(a, t);
ensures Set_Size(a) + 1 == Set_Size(Set_Add(a, t));
{
  var b: [T]bool;

  call b := Lemma_SetSize_Add(a, t);
}

pure procedure Lemma_Remove<T>(a: [T]bool, t: T)
requires Set_Contains(a, t);
ensures Set_Size(a) == Set_Size(Set_Remove(a, t)) + 1;
{
  var b: [T]bool;

  call b := Lemma_SetSize_Remove(a, t);
}

////////////////////////////////////////////////////////////////////////////////

/*
This is a two-layered proof of broadcast consensus.
In the first layer, the Broadcast and Collect yield procedures performed by each process are
converted into BROADCAST and COLLECT atomic actions, respectively.
In the second layer, the body of Main comprising the broadcast loop followed by the collect
loop are summarized.
This summarization is enabled by a precondition on COLLECT that holds only after the
broadcast loop is finished.
This precondition is used to show that COLLECT is a left mover.
*/

// processes deposit Broadcast and Collect permissions in this global
// variable once they are finished with the respective operations
var {:layer 0,2} {:linear} usedPermissions: UnitMap (One Permission);

// partial map of values broadcast by processes
var {:layer 0,2} values: Map Pid Val;

// input channels for each process
// each channel is a partial map from sender process identifiers to values
var {:layer 0,1} channels: [Pid](Map Pid Val);

// processes store their consensus decisions in this array
// goal of verification is to prove that all values in decisions are identical at the end
var {:layer 0,2} decisions: [Pid]Val;

// map of broadcast values, indexed by sender process identifier
// abstraction of channels in the program at layer 2
var {:layer 1,2} abs_channel: Map Pid Val;

function {:inline} Larger(a: Val, b: Val): Val { if a > b then a else b }

function Max(values: Map Pid Val): Val;

pure procedure {:inline 1} Max(xs: Map Pid Val) returns (max: int)
requires xs->dom != Set_Empty();
free ensures {:InlineAssume} max == Max(xs);
{
  var xs': Map Pid Val;
  var x: Pid;
  var v: Val;
  var max': Val;

  xs' := xs;
  x := Choice(xs'->dom);
  call v := Map_Get(xs', x);
  if (xs'->dom == Set_Empty()) {
    max := v;
  } else {
    call max' := Max(xs');
    max := Larger(v, max');
  }
}

pure procedure Lemma_Max(xs: Map Pid Val, i: Pid, v: Val)
requires !Map_Contains(xs, i);
ensures (var xs' := Map_Update(xs, i, v); Max(xs') == if xs->dom == Set_Empty() then v else Larger(v, Max(xs)));
{
  var extended, rest: Map Pid Val;
  var x: Pid;
  var w, max: Val;

  extended := Map_Update(xs, i, v);
  x := Choice(extended->dom);
  call max := Max(extended);
  if (x != i) {
    w := Map_At(xs, x);
    rest := Map_Remove(xs, x);
    call Lemma_Max(rest, i, v);
    call Lemma_Max(rest, x, w);
  }
}

////////////////////////////////////////////////////////////////////////////////

yield invariant {:layer 1} YieldInit#1({:linear} ps: UnitMap (One Permission));
preserves ps->dom == (lambda {:pool "A"} p: One Permission ::IsPid(p->val->i));
preserves (forall ii: Pid :: channels[ii] == Map_Empty());
preserves values->dom == AllPids();
preserves abs_channel == Map_Empty();
preserves usedPermissions->dom == Set_Empty();

yield invariant {:layer 1} YieldBroadcast({:linear} p: One Permission, i: Pid);
preserves IsPid(i) && p->val == Broadcast(i);
preserves (forall j: Pid:: IsPid(j) ==> !Map_Contains(channels[j], i));

yield invariant {:layer 1} YieldCollect({:linear} p: One Permission, i: Pid);
preserves IsPid(i) && p->val == Collect(i);
preserves channels[i] == abs_channel;
preserves (forall j: Pid:: Map_Contains(abs_channel, j) ==> IsPid(j));

invariant {:layer 2} CollectPre();
preserves abs_channel->dom == AllPids();
preserves (forall q: One Permission:: q->val is Broadcast && IsPid(q->val->i) ==> Map_Contains(usedPermissions, q));

////////////////////////////////////////////////////////////////////////////////

yield left procedure {:layer 2} Main({:linear_in} ps: UnitMap (One Permission))
requires call YieldInit#1(ps);
requires {:layer 2} Map_WellFormed(values);
requires {:layer 2} ps->dom == (lambda {:pool "A"} p: One Permission ::IsPid(p->val->i));
requires {:layer 2} (forall p: Pid :: Map_Contains(values, p) == IsPid(p));
requires {:layer 2} abs_channel == Map_Empty();
requires {:layer 2} usedPermissions->dom == Set_Empty();
ensures {:layer 2} (forall j: Pid:: IsPid(j) ==> decisions[j] == Max(values));
modifies abs_channel, usedPermissions, decisions;
{
  var i: Pid;
  var s: One Permission;
  var r: One Permission;
  var psb, psc: UnitMap (One Permission);

  assume {:add_to_pool "A", Broadcast(1)} true;
  psc := ps;
  call psb := Map_Split(psc, (lambda p: One Permission:: p->val is Broadcast && IsPid(p->val->i)));
  i := 1;
  while (i <= n)
  invariant {:layer 1,2} 1 <= i && i <= n + 1;
  invariant {:layer 1,2} psb->dom == (lambda p: One Permission:: p->val is Broadcast && i <= p->val->i && p->val->i <= n);
  invariant {:layer 2} abs_channel == Map_Exclude(values, (lambda p: Pid:: IsPid(p) && p >= i));
  invariant {:layer 2} (lambda p: One Permission:: p->val is Broadcast && IsPid(p->val->i)) == Set_Union(usedPermissions->dom, psb->dom);
  {
    s := One(Broadcast(i));
    call One_Get(psb, s);
    async call {:sync} Broadcast(s, i);
    i := i + 1;
  }

  assert {:layer 2} abs_channel == values;

  i := 1;
  while (i <= n)
  invariant {:layer 1,2} 1 <= i && i <= n + 1;
  invariant {:layer 1,2} psc->dom == (lambda p: One Permission:: p->val is Collect && i <= p->val->i && p->val->i <= n);
  invariant {:layer 1} (forall k: Pid :: IsPid(k) && k < i ==> channels[k] == Map_Empty());
  invariant {:layer 2} (forall q: One Permission:: q->val is Broadcast && IsPid(q->val->i) ==> Map_Contains(usedPermissions, q));
  invariant {:layer 2} (forall j: Pid:: 1 <= j && j < i ==> decisions[j] == Max(abs_channel));
  {
    r := One(Collect(i));
    call One_Get(psc, r);
    async call {:sync} Collect(r, i);
    i := i + 1;
  }
}

left action {:layer 2} BROADCAST({:linear_in} p: One Permission, i: Pid)
asserts IsPid(i) && p->val == Broadcast(i);
asserts Map_Contains(values, i);
asserts !Map_Contains(abs_channel, i);
{
  assume {:add_to_pool "A", Broadcast(i)} true;
  abs_channel := Map_Update(abs_channel, i, Map_At(values, i));
  call One_Put(usedPermissions, p);
}

yield procedure {:layer 1} Broadcast({:linear_in} p: One Permission, i: Pid)
refines BROADCAST;
requires call YieldBroadcast(p, i);
{
  var j: Pid;
  var v: Val;
  var {:layer 1} old_channels: [Pid](Map Pid Val);

  call {:layer 1} old_channels := Copy(channels);
  call v := get_value(i);
  j := 1;
  while (j <= n)
  invariant {:layer 1} 1 <= j && j <= n+1;
  invariant {:layer 1} channels ==
    (lambda jj: Pid :: (if IsPid(jj) && jj < j then Map_Update(old_channels[jj], i, v) else old_channels[jj]));
  {
    call send(v, p, j);
    j := j + 1;
  }
  call {:layer 1} abs_channel := Copy(Map_Update(abs_channel, i, v));
  call release_permission(p);
}

left action {:layer 2} COLLECT({:linear_in} p: One Permission, i: Pid)
requires call CollectPre();
asserts IsPid(i) && p->val == Collect(i);
{
  assume abs_channel->dom == AllPids();
  decisions[i] := Max(abs_channel);
  call One_Put(usedPermissions, p);
}

yield procedure {:layer 1} Collect({:linear_in} p: One Permission, i: Pid)
refines COLLECT;
requires call YieldCollect(p, i);
{
  var j: Pid;
  var sender: Pid;
  var d: Val;
  var v: Val;
  var {:layer 0,1} received: Map Pid Val;
  var {:layer 1} old_channels: [Pid](Map Pid Val);

  call {:layer 1} old_channels := Copy(channels);
  call {:layer 1} Assume(Map_WellFormed(abs_channel));
  received := Map_Empty();
  call {:layer 1} sender, v := receive(i);
  call Lemma_Max(received, sender, v);
  call Map_Put(received, sender, v);
  d := v;
  j := 2;
  while (j <= n)
  invariant {:layer 1} 2 <= j && j <= n + 1;
  invariant {:layer 1} received->dom != Set_Empty();
  invariant {:layer 1} Set_Size(received->dom) == j - 1;
  invariant {:layer 1} d == Max(received);
  invariant {:layer 1} Set_IsDisjoint(channels[i]->dom, received->dom);
  invariant {:layer 1} abs_channel == Map_Union(channels[i], received);
  invariant {:layer 1} old_channels == channels[i := old_channels[i]];
  {
    call {:layer 1} sender, v := receive(i);
    call Lemma_Max(received, sender, v);
    call Lemma_Add(received->dom, sender);
    call Map_Put(received, sender, v);
    assert {:layer 1} abs_channel->dom == Set_Union(channels[i]->dom, received->dom);
    assert {:layer 1} abs_channel->val == Map_Union(channels[i], received)->val;
    if (v > d) { d := v; }
    j := j + 1;
  }

  call Lemma_AllPids();
  call {:layer 1} Lemma_SetSize_Subset(abs_channel->dom, AllPids());
  call {:layer 1} Lemma_SetSize_Subset(received->dom, abs_channel->dom);
  assert {:layer 1} received == abs_channel;

  call set_decision(p, d);
}

////////////////////////////////////////////////////////////////////////////////

yield procedure {:layer 0} get_value(i: Pid) returns (v: Val);
refines both action {:layer 1} _
asserts IsPid(i) && Map_Contains(values, i);
{
  v := Map_At(values, i);
}

yield procedure {:layer 0} set_decision({:linear_in} p: One Permission, d: Val);
refines both action {:layer 1} _
asserts p->val is Collect;
{
  decisions[p->val->i] := d;
  call One_Put(usedPermissions, p);
}

yield procedure {:layer 0} send(v: Val, {:linear} p: One Permission, i: Pid);
refines left action {:layer 1} _
asserts IsPid(i) && p->val is Broadcast;
asserts !Map_Contains(channels[i], p->val->i);
{
  channels[i] := Map_Update(channels[i], p->val->i, v);
}

yield procedure {:layer 0} receive(i: Pid) returns (p: Pid, v: Val);
refines right action {:layer 1} _
asserts IsPid(i);
{
  var channel: Map Pid Val;

  channel := channels[i];
  assume Map_Contains(channel, p);
  call v := Map_Get(channel, p);
  channels[i] := channel;
}

yield procedure {:layer 0} release_permission({:linear_in} p: One Permission);
refines both action {:layer 1} _
{
  call One_Put(usedPermissions, p);
}

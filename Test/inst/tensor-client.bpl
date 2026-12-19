// RUN: %parallel-boogie -lib:base -lib:tensor -timeLimit:0 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

procedure Tensor1DSliceSubset(tensor: Tensor1D, k: int)
requires 0 <= k && k <= tensor->dim0;
requires tensor->stride0 > 0;
{
    var piece: Tensor1D;

    piece := Slice1D(tensor, k, tensor->dim0 - k);
    assume (forall {:pool "Tensor1DIndexSeed"} x: int :: (exists y: int:: {:add_to_pool "Tensor1DIndex", x + k} true));
    assert Set_IsSubset(Tensor1DAddrs(piece), Tensor1DAddrs(tensor));
}

pure procedure Tensor1DSliceRemove(tensor: Tensor1D, k: int, {:linear_in} addresses: UnitMap (One int))
    returns ({:linear} remaining: UnitMap (One int), {:linear} removed: UnitMap (One int))
requires 0 <= k && k <= tensor->dim0;
requires tensor->stride0 > 0;
requires Set_IsSubset(Ones(Tensor1DAddrs(tensor)), addresses->dom);
{
    var piece: Tensor1D;

    piece := Slice1D(tensor, k, tensor->dim0 - k);
    remaining := addresses;
    assume (forall {:pool "Tensor1DIndexSeed"} x: int :: (exists y: int :: {:add_to_pool "Tensor1DIndex", x + k} true));
    call remaining, removed := Map_Split_Wrapper(remaining, Tensor1DAddrs(tensor), Tensor1DAddrs(piece));
    assert removed->dom == Ones(Tensor1DAddrs(piece));
    assert Set_IsSubset(Ones(Set_Difference(Tensor1DAddrs(tensor), Tensor1DAddrs(piece))), remaining->dom);
}

pure procedure Tensor1DSliceRemoveAndReturn(tensor: Tensor1D, k: int, {:linear_in} addresses: UnitMap (One int))
    returns ({:linear} addresses': UnitMap (One int))
requires 0 <= k && k <= tensor->dim0;
requires tensor->stride0 > 0;
requires Set_IsSubset(Ones(Tensor1DAddrs(tensor)), addresses->dom);
ensures Set_IsSubset(Ones(Tensor1DAddrs(tensor)), addresses'->dom);
{
    var piece: Tensor1D;
    var remaining: UnitMap (One int);
    var removed: UnitMap (One int);

    piece := Slice1D(tensor, k, tensor->dim0 - k);
    remaining := addresses;
    assume (forall {:pool "Tensor1DIndexSeed"} x: int :: (exists y: int :: {:add_to_pool "Tensor1DIndex", x + k} true));
    call remaining, removed := Map_Split_Wrapper(remaining, Tensor1DAddrs(tensor), Tensor1DAddrs(piece));
    call addresses' := Map_Join_Wrapper(remaining, Set_Difference(Tensor1DAddrs(tensor), Tensor1DAddrs(piece)),
                                        removed, Tensor1DAddrs(piece));
}

procedure Tensor1DRepeatedSlices(tensor: Tensor1D)
requires 0 <= tensor->dim0;
requires tensor->stride0 > 0;
{
    var processed, remaining, piece: Tensor1D;
    var consumed, size: int;

    consumed := 0;
    processed := Slice1D(tensor, 0, consumed);
    remaining := tensor;
    while (0 < remaining->dim0)
    invariant 0 <= consumed && consumed <= tensor->dim0;
    invariant remaining == Slice1D(tensor, consumed, tensor->dim0 - consumed);
    invariant processed == Slice1D(tensor, 0, consumed);
    {
        havoc size;
        assume 0 < size && size <= remaining->dim0;

        // Supply index translations without adding mathematical assumptions.
        assume (forall {:pool "Tensor1DIndexSeed"} x: int :: (exists y: int :: {:add_to_pool "Tensor1DIndex", x,  x + consumed} true));

        piece := Slice1D(remaining, 0, size);
        assert Set_IsSubset(Tensor1DAddrs(piece), Tensor1DAddrs(remaining));
        assert Set_IsDisjoint(Tensor1DAddrs(processed), Tensor1DAddrs(piece));
        
        remaining := Slice1D(remaining, size, remaining->dim0 - size);
        consumed := consumed + size;
        processed := Slice1D(tensor, 0, consumed);
        assert Set_IsSubset(Tensor1DAddrs(piece), Tensor1DAddrs(processed));
    }
    assert consumed == tensor->dim0;
    assert processed == tensor;
}

procedure Tensor1DSplitSubsetDifference(tensor: Tensor1D, k: int)
requires 0 <= k && k <= tensor->dim0;
requires tensor->stride0 > 0;
{
    var slice_0, slice_1: Tensor1D;
    var ids, ids_0, ids_1: [int]bool;

    ids := Tensor1DAddrs(tensor);
    slice_0 := Slice1D(tensor, 0, k);
    slice_1 := Slice1D(tensor, k, tensor->dim0 - k);
    ids_0 := Tensor1DAddrs(slice_0);
    ids_1 := Tensor1DAddrs(slice_1);
    assume (forall {:pool "Tensor1DIndexSeed"} x: int ::
        (exists y: int :: {:add_to_pool "Tensor1DIndex", x, x + k} true));
    assert Set_IsSubset(ids_1, Set_Difference(ids, ids_0));
}

procedure Tensor1DSplitDisjoint(tensor: Tensor1D, k: int)
requires 0 <= k && k <= tensor->dim0;
requires tensor->stride0 != 0;
{
    assert (forall x: int ::
        !(Tensor1DAddrs(Slice1D(tensor, 0, k))[x] &&
          Tensor1DAddrs(Slice1D(tensor, k, tensor->dim0 - k))[x]));
}

procedure Tensor2DSplitDisjoint(tensor: Tensor2D, k: int)
requires 0 <= k && k <= tensor->dim0;
requires 0 <= tensor->dim1;
requires tensor->stride0 == tensor->dim1 * tensor->stride1;
requires tensor->stride1 != 0;
{
    assert (forall x: int ::
        !(Tensor2DAddrs(Slice2D(tensor, 0, 0, k, tensor->dim1))[x] &&
          Tensor2DAddrs(Slice2D(tensor, k, 0, tensor->dim0 - k, tensor->dim1))[x]));
}

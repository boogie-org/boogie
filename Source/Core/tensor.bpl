datatype Tensor1D {
    Tensor1D(start: int, dim0: int, stride0: int)
}

function {:inline} Slice1D(tensor: Tensor1D, pos0: int, dim0: int): Tensor1D {
    Tensor1D(tensor->start + pos0 * tensor->stride0, dim0, tensor->stride0)
}

function {:inline} Tensor1DAddrs(tensor: Tensor1D): [int]bool {
    (lambda x: int ::
        (exists {:pool "Tensor1DIndex"} i: int :: {:add_to_pool "Tensor1DIndexSeed", i}
        0 <= i && i < tensor->dim0 && x == tensor->start + i * tensor->stride0))
}

datatype Tensor2D {
    Tensor2D(start: int, dim0: int, dim1: int, stride0: int, stride1: int)
}

function {:inline} Slice2D(tensor: Tensor2D, pos0: int, pos1: int, dim0: int, dim1: int): Tensor2D {
    Tensor2D(tensor->start + pos0 * tensor->stride0 + pos1 * tensor->stride1,
             dim0, dim1, tensor->stride0, tensor->stride1)
}

function {:inline} Tensor2DAddrs(tensor: Tensor2D): [int]bool {
    (lambda x: int :: (exists i, j: int ::
        0 <= i && i < tensor->dim0 && 0 <= j && j < tensor->dim1 &&
        x == tensor->start + i * tensor->stride0 + j * tensor->stride1))
}

# Poincaré–Miranda for finite parameter boxes

The [finite interpolation argument](../fpp-shapes.tex) needs a simultaneous zero of a continuous residual on a product of real intervals. The signs are imposed component by component on opposite faces. `ProofAtlas.FPP.miranda` gives this conclusion in every finite dimension. `miranda_weak` allows weak signs and intervals of length zero. `brouwer_box` follows by applying the weak theorem to x − f(x).

## Independent proof

The proof uses only Mathlib. A grid cell has a lower corner x and a finite set S of axes. Its side lengths are one on S and zero elsewhere. Labels take values in ℤ/2. Write d for the operation that sums a function over all upper and lower faces. The identity d² = 0 follows by swapping the two removed axes. Each codimension-two face occurs twice.

Given vertex labels uᵢ and a list of coordinates, define a cell count recursively. The empty list has count one. For a list starting with i, multiply the count for the remaining list by uᵢ at the lower corner and apply d. Every such count is closed under d. When a label in the list is constant throughout a cell, its count is zero. This follows by pulling a constant first label through d or applying the same argument to each face for a later label.

Now require the i-th label to be zero on the lower i-face of the grid and one on its upper face. Summing the count over unit cells telescopes in each direction. Every side face for a later label has zero count. The first lower face contributes zero, and the first upper face contributes the lower-dimensional sum. Induction gives total count one. A cell with nonzero count therefore has changes in every label.

Label a vertex by the sign of the corresponding function component. On a face where the component is zero, use its prescribed face label. At the lower corner of a mixed cell each component differs from a value of the opposite weak sign at another vertex of the cell. Uniform continuity makes all the components arbitrarily small at that same corner as the mesh is refined. The norm has a minimum on the compact box, hence this minimum is zero.

## Lean map

| Step | File and declarations |
|---|---|
| Face cancellation and constant labels | [Cubical](../ProofAtlas/FPP/Cubical.lean) · `Cubical.d_d`, `Cubical.d_count`, `Cubical.count_zero` |
| Telescoping and parity | [Parity](../ProofAtlas/FPP/Parity.lean) · `Cubical.stokes`, `Cubical.odd_count`, `Cubical.mixed_cell` |
| Common zero and fixed point | [Miranda](../ProofAtlas/FPP/Miranda.lean) · `Cubical.small_value`, `miranda_weak`, `miranda`, `brouwer_box` |

These results supply the topological step. The signs and continuity of the first-passage time functions are separate analytical requirements of the interpolation argument.

# Effective finite samples for problem 326

This note covers §8.2 and the distance certification in §8.4 of the [second manuscript](../fpp-shapes.tex). Names in the first two sections are in `ProofAtlas.FPP.Lattice.Atoms`.

## Selecting rows with at most k sites

For k ≥ 1 and any finite list X of rational points on the sup unit sphere, let A be `boundedData k k (castPoint ∘ X)`. The set A consists of the samples of laws with at most k atoms in [0,k], together with zero. The proof uses [boundedData_eq](../ProofAtlas/FPP/CompactAtoms.lean) to divide all locations by k. The normalized incidence relation permits coincident sites and unused labels. Multiplying the samples by k recovers A.

The downward rounding in [Rounding.lean](../ProofAtlas/FPP/Rounding.lean) creates a potential extra atom at zero. Simply retaining only rows with at most k atoms could discard the row which supplies the bracket. The following finite criterion handles the extra mass.

* [AtomRows.lean](../ProofAtlas/FPP/AtomRows.lean) defines `Accepts k c` and the executable filter `atomRows k m`. There must be a list of k sites among 0, 1/m, …, 1 containing every nonzero site of positive mass. If zero is absent from this list, the total mass at zero must be at most 1/m².
* `chosen_accepts` uses the list of rounded original sites. If that list omits zero then every sample sent to zero belongs to the lost-mass event of `Rounding.total_lost`. Thus `choose_atomRow` supplies a selected row whose lower and upper bounds enclose the original law in every direction simultaneously.
* [RestoreAtoms.lean](../ProofAtlas/FPP/RestoreAtoms.lean) proves `restore_atomRow`. If zero occurs in the list the law is already suitable. Otherwise move its mass to a listed site. This only increases the edge times, and the probability of an increase greater than 1/m is at most 1/m². Hence [coupled_bracket](../ProofAtlas/FPP/Coupling.lean) puts this genuine k-site law within the very same bracket. This step gives the reverse inclusion needed for a Hausdorff estimate.

## Rational Hausdorff approximation

[RationalEval.lean](../ProofAtlas/FPP/RationalEval.lean) implements the rational direction grid rounding and `rationalEval`. The lemma `rationalEval_error_bracket` gives error at most `errorRat n` for any law bracketed by the row at mesh m = n+1. It uses the grid error and the Lipschitz bound for the time constant.

[AtomNet.lean](../ProofAtlas/FPP/AtomNet.lean) defines `net k X n` by evaluating every selected row on X, multiplying by k and adjoining zero. The following guarantees hold for all n.

| Declaration | Result |
| --- | --- |
| `net_covers` | Every point of A is within k × `errorRat n` of a computed sample. |
| `net_witness` | Every computed sample is within that distance of a point of A. |
| `net_hausdorff` | The Hausdorff distance in the sup norm is bounded by `netError k n` = k × `errorRat n`. |
| `netError_tendsto` | This rational bound tends to zero for each k. |

[AtomDistance.lean](../ProofAtlas/FPP/AtomDistance.lean) gives the general distance algorithm in §8.2. For rational samples `netDistance` computes the minimum sup distance to the finite net. The proof `netDistance_error` bounds the absolute difference from the actual infimum distance to A by `netError k n`. For arbitrary computable sample vectors, `sampleDistance` takes a rational approximation routine, calls it at half the requested tolerance and searches for the first net with error below the other half. The proof `sampleDistance_spec` gives strict error below the full tolerance whenever the supplied routine fulfills its stated error bound.

## Certifying separation of a rational stage

The declarations here are in `ProofAtlas.FPP.Exclusion`. [StageRows.lean](../ProofAtlas/FPP/StageRows.lean) halves the edge times of a rational stage supported in [1,2]. The lemma `realize` finds representations of this rescaled law among the finite rows at arbitrarily large levels by clearing denominators. The lemma `represents_error` bounds the error after rescaling by twice the table error.

[StageGap.lean](../ProofAtlas/FPP/StageGap.lean) implements `GapTest k P δ Y n` for k ≥ 1, a valid stage code P, a rational δ and a list Y of 2k rational directions. At level n it checks for a representation of the stage on the mesh n+1 and checks every point of the finite net. For each such point at least one coordinate must differ from the computed stage sample by more than δ + (k+2) × `errorRat n`. The proof `gap_sound` yields the actual lower bound δ for the distance to A. Conversely, `gap_complete` proves that if the actual distance is at least δ then every rational δ′ < δ passes at some finite level. Thus the search can certify strictly positive separation without deciding equality or zero distance.

[StageSearch.lean](../ProofAtlas/FPP/StageSearch.lean) enumerates encodings of extension lists, candidate budgets, rational direction lists and mesh indices together. `Eligible` requires the extension constraints, a positive budget b at most half the current budget and a successful certificate with threshold 16b. The proof `eligible_exists` derives a witness from `Supply`, the geometric existence statement, by decreasing the threshold before calling `gap_complete`. The executable function `next` takes the least passing encoding by `Encodable.choose`. The proof `next_spec` gives the extension, budget decrease and certified gap for this stage. Neither the search predicate nor the stage output needs to evaluate the geometric proof.

## Computing rational polygons for the stages

[StagePolygon.lean](../ProofAtlas/FPP/StagePolygon.lean) gives the polygon approximation used at the end of §8.4. For a row representing a stage after halving, set E = `errorRat n` at mesh n+1. In each grid direction v, take v divided by twice the rational upper entry. The convex hull of these rational points and zero lies in the stage ball by `meshPolygon_subset`.

To approximate a point tu of the ball with ‖u‖ = 1, note that 0 ≤ t ≤ 1 because every edge time is at least one. Snap u to a grid direction v at distance at most E. The denominator at v exceeds the gauge at u by at most 2E. Consequently tv/(1+2E) belongs to the computed hull. The direction error costs at most E, and scaling down costs at most 2E. Thus `meshPolygon_error` gives Hausdorff distance at most 3E. The function `stagePolygon` searches for a representation meeting the requested tolerance and returns a finite set of rational generators. The guarantees are `stagePolygon_nonempty`, `stagePolygon_subset`, `rationalHull_compact` and `stagePolygon_error`.

## Polar vertices for (4.3)

[PolarVertices.lean](../ProofAtlas/FPP/PolarVertices.lean) proves `Lattice.polarVertices_eq`. If zero is interior to the rational hull of a finite set S, the polar of that hull is the rational hull of `polarVertices S`. This executable routine intersects the polar constraints in pairs, filters by all inequalities and includes zero. Parallel pairs contribute only zero under the field convention for division by zero. To prove the result, `polarBody_compact` obtains bounds in both senses of each axis by using a ball around zero. At each extreme point there are two linearly independent active constraints. Otherwise a sufficiently small displacement in either sense of a direction tangent to all active constraints would remain feasible. The finite rational intersections therefore include all extreme points. Krein–Milman and closedness of the finite hull yield equality.

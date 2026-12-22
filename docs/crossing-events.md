# Oriented crossing events for problem 326

These lemmas support the proof of strict separation of the directional contact thresholds used in the interpolation arguments. They are in `ProofAtlas.FPP.Lattice`. The [contact threshold proof](cone.md) uses them to turn finite crossings at one parameter into long paths at a slightly smaller one.

## Locality, stationarity and parameter dependence

In [Junction.lean](../ProofAtlas/FPP/Junction.lean), `Oriented.Mesh.Good o` asks for a reflected crossing of three ticks from the center o and an outgoing crossing of q+3 ticks from a translated center. These two crossings may use common edges.

| Step | Declaration | Proof |
| --- | --- | --- |
| Measurability | [Mesh.good_measurable](../ProofAtlas/FPP/CrossingEvents.lean) | The two crossing conditions are preimages of the measurable events in [Tube.lean](../ProofAtlas/FPP/Tube.lean). |
| Translation | [Mesh.good_shift](../ProofAtlas/FPP/CrossingEvents.lean) | The failure event at o is the preimage under translation by o of the failure event at zero. Translation preserves the i.i.d. product measure for every edge law. |
| Finite set of edges | [Mesh.good_congr](../ProofAtlas/FPP/CrossingEvents.lean) | The value of the event only depends on the induced edge set of the box of radius (8q+60)n about o. A crossing with m ticks can be checked in a box of radius (8m+2)n by `tube_congr`. The displacement of the launch center costs at most 20n in the sup norm. |
| Independent separated blocks | [Mesh.good_indep](../ProofAtlas/FPP/CrossingEvents.lean) | Pairwise distances strictly greater than 2(8q+60)n give disjoint edge sets. [localEvent.indep](../ProofAtlas/FPP/CellIndependence.lean) gives joint independence of the failures for an arbitrary index type. |
| Dependence on the Bernoulli probability | [twoPoint_cylinder](../ProofAtlas/FPP/Cylinder.lean), [Mesh.good_continuous](../ProofAtlas/FPP/CrossingEvents.lean) | For any measurable event determined by finitely many bonds, couple the fields for varying p by common uniform samples. Almost surely none of the finitely many samples equals the limiting parameter. The indicator is then eventually constant along every convergent parameter sequence. Dominated convergence gives continuity of the probability. |

[HighMesh.lean](../ProofAtlas/FPP/HighMesh.lean) uses a union bound in `Mesh.miss_le` and the finite-event continuity in `high_mesh`. Thus any strict upper bound on the failure probability persists for some smaller parameter, provided the original parameter is positive.

## From colors to a bound on joint failure

[ColoredFailure.lean](../ProofAtlas/FPP/ColoredFailure.lean) proves `joint_failure` for a finite color set of size c, joint independence within each color, and failure probabilities at most rᶜ, where 0 ≤ r ≤ 1. For any finite set S of m centers some color appears at least m/c times when m is positive. Restricting the failure event to this color gives an upper bound of rᵐ. The empty set is covered as well. `joint_failure_square` specializes to c = D².

[Mesh.alive_pos](../ProofAtlas/FPP/Cone.lean) uses the coloring from [MeshColor.lean](../ProofAtlas/FPP/MeshColor.lean). Its separation lemma supplies the distance required by `good_indep`, and `good_shift` reduces all single-block estimates to the one at zero. The joint bound is the input to [peierls](../ProofAtlas/FPP/Peierls.lean).

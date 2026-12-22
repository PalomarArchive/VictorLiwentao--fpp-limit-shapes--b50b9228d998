# Almost sure convergence and the random wet set

[Manuscript, §2](../fpp-shapes.tex) · [Definitions and the directional L¹ proof](detours.md) · [Overall map](326.md)

All declarations below use the namespace `ProofAtlas.FPP.Lattice`. This part replaces the cited almost sure convergence results by proofs on the product field. It uses the second moment of the minimum of four samples and includes normalized laws with zero time constant.

| Paper location | Lean declarations | Conclusion |
|---|---|---|
| (2.1), upper bound | [ae_block_lln, ae_period_bound, ae_some_period, ae_ray_upper](../ProofAtlas/FPP/RayAlmostSure.lean) | Along every lattice ray, the limsup of the time per step is at most the expected time constant. |
| (2.2), local fluctuations | [boxCost_sq, row_variance, row_tail](../ProofAtlas/FPP/RowTail.lean) | The cost of a run of n translates of the radius-three crossing exceeds 3000n with probability at most 100/n. |
| Parallel routes | [corridors_independent, run_bound, square_bound](../ProofAtlas/FPP/Corridors.lean) | A fast vertical route, one fast member of each horizontal pair, and short endpoint connectors control every site in the square. |
| Connector tails | [sum_below, tail_tsum, conn_sum](../ProofAtlas/FPP/Dyadic.lean) | The sum of connector failure probabilities weighted by the number of endpoints at dyadic scales is finite. |
| Simultaneous bound in a square | [badSquare_le, square_ae](../ProofAtlas/FPP/Square.lean) | Almost surely, at all sufficiently large dyadic scales n, passage times in the square differ from the anchor time by at most 10000n. |
| Uniform lower bound | [ae_kept_lower, ae_lower_all](../ProofAtlas/FPP/AlmostLower.lean) | Finitely many successful linear certificates give a uniform lower estimate in every direction. |
| Uniform upper bound and combination | [dyadic_tile, dyadic_annulus, ae_anchor_upper, ae_upper_all, normalized_limit](../ProofAtlas/FPP/AlmostUpper.lean) | For all normalized laws the relative error outside a sufficiently large random radius is arbitrarily small, uniformly over vertices. |
| (2.1)–(2.2), original units | [NormalizedLimit.ae_uniformError, NormalizedLimit.ae_lawTime, UniformError.box, NormalizedLimit.ae_normalized_ray, NormalizedLimit.ae_lawTime_ray](../ProofAtlas/FPP/ShapeScaling.lean) | One full-probability event covers all tolerances, rays and bounded families of scaled endpoints. |
| §1, actual random limit | [wetRegion, ShapeInclusions, UniformError.eq_of_inclusions, UniformError.shape_of_coercive, NormalizedLimit.shape_iff, NormalizedLimit.excludes_noninterior](../ProofAtlas/FPP/ShapeInclusions.lean) | Among compact candidates, almost sure inner and outer inclusions are equivalent to equality with the unit ball. This also excludes every compact candidate without the origin in its interior. |

## Proof and audit

Choose a step vector kz whose mean cost per unit k is strictly below the proposed upper slope on the ray z. Enlarge a finite box of radius b until its crossing expectation also meets that strict bound. The translates indexed by each fixed residue modulo 2b+1 have disjoint edge supports. Pairwise independence suffices for the strong law. Summing these finitely many estimates controls passage along multiples of the period p = k(2b+1). For n = qp+r, travel to rz first. The cost of this prefix takes only finitely many values for a fixed environment. Apply the estimate on period multiples in the translated field, simultaneously for all r. This avoids needing tail estimates for remainders with moving starting points.

A separate argument handles deviations between rays. In a row of radius-three boxes the variance of each cost is at most 1458². Nonnegativity of the variance of a difference bounds the covariance of any two boxes by 1458². At most thirteen terms in each covariance row can be nonzero because centers separated by more than six have disjoint edge supports. The full variance is at most 13 · 1458² · n, and the expectation is at most 1458n. Chebyshev at deviation 1500n gives the stated 100/n bound.

In each square of side n, use one vertical route of length 2n and two horizontal routes per row at vertical separation eight. The radius-three supports of each such pair are disjoint. The union bound over n pairs costs at most 10000/n. There are n² possible length-eight connectors. An individual second-moment Markov bound would give only a constant after this union bound. Instead, put n = 2ᵏ and use the same connector cost distribution at every site by stationarity. For a fixed squared cost X, the sum of 4ᵏ over all k with 4ᵏ < X is at most 2X. Integrating makes the entire series of connector errors finite. Borel–Cantelli applies to each sequence of anchors, with no independence assumption across scales.

For a tolerance ε, choose an integer M > 11459/ε. Tile the annulus with radii Mn to 2Mn by squares of side n = 2ᵏ. Their anchors lie on a fixed finite list of rays. The upper ray error n, within-square fluctuation 10000n and seminorm variation 1458n add to 11459n. For the lower bound select a single level with uniform gap below ε/2 using Theorem 4.1. Apply the almost sure additive lower certificate simultaneously to every retained rational form, absorbing the finitely many additive errors outside a sufficiently large radius. The zero entry causes no difficulty. The finite crossing estimates underlying Theorem 4.1 use directional convergence in probability and the strip argument. They require no almost sure shape theorem, so this dependency is acyclic.

For the original law, divide each edge by its positive four-sample moment scale. The product field has exactly the normalized law, and passage times scale identically for every environment. A countable family of tolerances suffices for a simultaneous full-probability event. The finite exceptions at any given precision can be absorbed into a single additive constant. This gives (2.2) for every fixed C > 0, with a real scale parameter.

The wet set is the union of the closed half-unit squares about lattice sites reached by time t. Every real point lies in such a square around some lattice site. The Lipschitz bound transfers the additive estimate to the full square. A positive lower bound for the time constant on the unit sphere then gives both inclusions. Conversely, along each real ray, every point with time constant strictly below one is eventually wet at the corresponding scale. Eventual wetness implies time constant at most one. Taking the inclusion tolerance to zero and using closedness yields equality with the proposed body. When that body is compact, the identically zero seminorm is impossible, so the lower bound follows from square symmetry. This proves the equivalence for each compact candidate without assuming positivity for arbitrary subcritical laws.

## Positivity from a finite set

[Exponential](../ProofAtlas/FPP/Exponential.lean) and [PositiveFlux](../ProofAtlas/FPP/PositiveFlux.lean) connect the unweighted finite-size criterion to strict positivity of the time constant in §2. The input to these two modules is a finite vertex set S containing zero for which the expected number of oriented outgoing edges whose tail is connected to zero inside S is less than one. Call this expectation f.

| Step | Lean declarations in `ProofAtlas.FPP.Lattice.Explore` |
|---|---|
| Last departure and continuation avoiding the explored cluster | `last_exit`, `link_shift`, `beyond_local`, `beyond_le` |
| Independence of the continuation and the exact exploration event | `via_le` |
| Multiplicative bound on zero-cost escapes | `escape_subset_via`, `escape_step`, `escape_decay` |
| Rare zero-cost paths and small positive edges | `longLinks_small`, `tiny_tendsto` |
| Positive passage-time slope | `axis_threshold`, `axis_subset`, `positive_of_small_flux` |

Expose the component C of the origin inside S. The event that the component equals C depends only on edges inside S touching C. On an open walk to a distant endpoint, take the last departure from C. Its next vertex must lie outside S by maximality of the explored component. The remaining walk avoids C and only sees unexposed edges. For a given exit, sum over the disjoint events specifying C and bound the continuation by stationarity. Dropping the constraint that the exit edge itself is open gives an upper bound. Summing over exits proves that escape past radius kL costs at most fᵏ, where L is one plus the maximum radius in S.

Take H = 4, use the form q(x) = δ x₁ and bound its norm by a = δ. The threshold in Lemma 3.1 is independent of δ > 0. For ℓ = kL, a zero-cost crossing in (3.2) requires escape past ℓ from one of ℓ² possible starts. Its probability is at most ℓ² fᵏ. First choose k so this is below half the threshold. Then hold the entire enlarged window fixed. The probability that some edge in that window has cost in (0, 1/(m+1)] tends to zero by continuity from above and finiteness of the window. Choose m to pay less than half the threshold and set δ = 1/(8ℓ(m+1)). On the complement of that exception every qualifying crossing costs at most 8δℓ and consists entirely of zero-cost edges. Lemma 3.1 now gives the lower bound δ in the horizontal direction. This argument tolerates arbitrary atoms and does not use a shortest-path selection.

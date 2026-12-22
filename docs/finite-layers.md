# Finite interpolation by nested jumps

[Manuscript §6](../fpp-shapes.tex) · [Poincaré–Miranda](miranda.md)

The finite construction uses j jumps and one base variable. Every direction is represented by v(s) = ((1+s)/2,(1−s)/2). For a list of 2j+1 directions in descending order of their contact probabilities, the formal proof produces a single nondegenerate closed box of time constants. Each point is achieved by a law supported on at most j+1 values, and also by a law admitting a smooth density on ℝ. Both laws are supported in [1,1+ε]. The strict interior gives an open box.

## Lean theorem map

Declarations here lie in `ProofAtlas.FPP.Lattice` unless otherwise indicated.

| Step | Source and declarations | Result |
|---|---|---|
| Smooth perturbation | [Noise](../ProofAtlas/FPP/Noise.lean) · `Noise.law`, `smoothed`, `continuous_smoothed`, `lawTime_smoothed` | Add independent noise with a normalized bump density of radius σ/4 centered at σ/2. Weak continuity follows from product and pushforward continuity. Original weights X ≥ 1 and perturbed weights Y satisfy X ≤ Y ≤ (1+σ)X. The same two inequalities hold for the time constants. |
| Actual density | [NoiseDensity](../ProofAtlas/FPP/NoiseDensity.lean) · `SmoothDensity`, `Noise.mixture_eq`, `smoothed_density` | For a finite input law supported on [1,M], the real pushforward of the perturbed law has the stated finite mixture of translated bumps as Lebesgue density. The mixture is nonnegative and infinitely differentiable, with topological support in [1,M+σ]. |
| Nested jumps | [FiniteLayers](../ProofAtlas/FPP/FiniteLayers.lean) · `Layers.value`, `law`, `few_atoms`, `continuous_law`, `continuous_time`, `continuous_noisy_time` | The common uniform variable activates nested sets of jumps. Cardinality distinguishes all active subsets, giving at most j+1 atoms. Moving finitely many thresholds changes the layer values continuously almost everywhere at each parameter. Bounded test functions give weak continuity, then normalization gives continuity of the actual time constants. |
| Indexing | [LayerSlots](../ProofAtlas/FPP/LayerSlots.lean) · `Layers.Slot`, `Ordered`, `BoxRealized` | Two observations for each jump and one for the base. Ordering is stated using the minimum probability giving contact in each direction. |
| Face estimates | [LayerBounds](../ProofAtlas/FPP/LayerBounds.lean) · `Layers.jump_lower`, `odd_upper`, `even_upper`, `time_last` | The bounds in the face table of §6 hold for all allowed inputs. |
| Choice of constants | [LayerPlan](../ProofAtlas/FPP/LayerPlan.lean) · `Layers.Ordered.plan` | Thresholds interleave strictly. The positive sizes are chosen by induction in increasing jump index, with explicit room for all later heights and the base. |
| Opposing faces | [LayerFaces](../ProofAtlas/FPP/LayerFaces.lean) · `Layers.Plan.input_gap`, `output_gap`, `lower_face`, `upper_face` | Using coordinates h, tᵢ and −pᵢ gives the same orientation in each component. Both parameter-to-output maps are continuous on their common compact box. |
| Simultaneous interpolation | [NoisyBox](../ProofAtlas/FPP/NoisyBox.lean) · `ProofAtlas.FPP.noisy_box`, [OpenBox](../ProofAtlas/FPP/OpenBox.lean) · `Layers.open_box` | One sufficiently small σ works on every face. Apply Poincaré–Miranda separately to obtain exact atomic and smooth realizations of every target in one common box. |

## Audit of the upper bounds

Write θ(s) for the smallest probability at which the two-point law has time one in direction s. Choose all heights and the base with sum strictly below min(1,ε). The maximum possible edge weight is then below two. If U ≤ θ(s), all jumps with activation threshold at least θ(s) vanish. The remaining jumps are bounded by their allocated heights. If U > θ(s), the reference two-point variable is two, already an upper bound on every weight. Together these estimates bound the full variable by the two-point variable times one plus the base and the exceptional heights. The reference time is exactly one. This proves both upper face bounds without assumptions on a separate prefix law.

For a lower face estimate keep just one jump of allowed height w ≤ 1. At each edge the full variable dominates (1−w)·1 + w·Z, where Z is the two-point variable at the comparison threshold. The joint concavity estimate gives the positive gain w(μ_Z−1). For the last observation all jumps vanish in the contact event. The lower bound from the base and the upper comparison coincide, including when j = 0.

## Extreme vertices

[BoxCertificate](../ProofAtlas/FPP/BoxCertificate.lean) proves `Layers.samples_mono` by coupling the values at each fixed uniform draw. Each output is nondecreasing in every input because the threshold coordinates use −pᵢ. In `Layers.realize_vertices` the certificate for each coordinate i contains two comparisons. Use the largest vertex on its lower face and the smallest vertex on its upper face. Strict slack at those vertices transfers to the entire face. A single positive noise radius preserves every inequality and the support bound, so each point in the specified target rectangle is attained in both classes.

[PlanSequence](../ProofAtlas/FPP/PlanSequence.lean) proves `Layers.Mesh.plan_sequence`. Rounding input endpoints inward at denominator n leaves each vertex inside the original box. The endpoint error is at most 1/n in each coordinate. Continuity on this box and strict separation of the original face bounds give simultaneous certificates for the middle thirds of every output interval for all sufficiently large n. The proof checks signed integer bounds, the height budget and the strict reserve for noise at the rounded upper endpoint.

## Non-identification by finite samples

[Sector](../ProofAtlas/FPP/Sector.lean) proves `sector_lawTime` and `sector_radius` using the absolute coordinates, coordinate exchange and positive homogeneity. A direction on the square is equivalent to (1,t) with t the smaller absolute coordinate. Its representative on the diamond has parameter (1−t)/(1+t) and the time constants differ by the factor 1+t.

[NonIdentifiability](../ProofAtlas/FPP/NonIdentifiability.lean) proves the corollary after §6.4. In `smooth_nonidentification` the input is any finite sequence on the unit square, with repetitions allowed. Take the distinct sector representatives, append one unused representative and vary just its target. The shapes differ because their gauges differ there. The three polynomial statements `smooth_gauge_polynomial`, `smooth_rayRadius_polynomial` and `smooth_radius_polynomial` apply to the gauges and radial multipliers on the diamond and the actual radii on the square respectively. Their common argument uses the Cartesian product of infinite coordinate sets inside the realizable data. Rescaling and taking reciprocals preserve infinitude coordinate by coordinate.

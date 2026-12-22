module
public import ProofAtlas.FPP.Bridge

/-!
# Limit shapes of planar i.i.d. first-passage percolation

The statements agree with `Challenge.lean`, which contains every definition they use. The module
`Bridge` derives them from the theorems of the library.
-/

@[expose] public noncomputable section
namespace FirstPassageShapes
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal Pointwise ContDiff
variable {n : ℕ}
variable {d : ℕ}

/-! ### The results -/

/-- **The shape theorem.** Every admissible law has exactly one compact limit shape. It is convex
and contains the origin in its interior. -/
theorem limitShape_existsUnique {ν : ProbabilityMeasure ℝ≥0} (hν : Admissible ν) :
    ∃ K, IsLimitShape ν K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ ∀ K', IsLimitShape ν K' → K' = K :=
  existsUnique hν

/-- **The radial criterion.** A compact convex set is the limit shape of some admissible law
exactly when the origin is an interior point and the tests are bounded. -/
theorem radial_criterion {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν, IsLimitShape ν K) ↔ 0 ∈ interior K ∧ BddAbove (range (test K)) :=
  criterion hK hc

/-- **The least moment.** If the tests are bounded, they converge to their supremum, which is the
least moment scale of a law with limit shape `K`. Otherwise they tend to infinity. -/
theorem optimal_moment {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : 0 ∈ interior K) :
    (BddAbove (range (test K)) → IsLeast (momentScales K) (⨆ k, test K k) ∧
      Tendsto (test K) atTop (𝓝 (⨆ k, test K k))) ∧
    (¬BddAbove (range (test K)) → momentScales K = ∅ ∧ Tendsto (test K) atTop atTop) :=
  moment hK hc h0

/-- Every linear form in the tests has at most two nonzero coefficients. -/
theorem tests_sparse (c : Counts n) (t) :
    (Finset.univ.filter fun v => testForm c t v ≠ 0).card ≤ 2 :=
  sparse c t

/-- **The dimension of the radial data.** For `d` distinct directions in the sector, the gauge
values realized by laws on at most `k` points form a set of Hausdorff dimension
`min d (2k - 1)`. -/
theorem radial_dimension {k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) :
    dimH (radialData k S) = min (d : ℝ≥0∞) ((2 * k - 1 : ℕ) : ℝ≥0∞) :=
  dimension hk hS hi

/-- **Independent radii.** For `d ≤ 2k - 1` distinct directions and `ε > 0` there is a box with
nonempty interior in which all gauge values are realized both by a law on at most `k` points of
`[1, 1 + ε]` and by a law with a smooth density supported in `[1, 1 + ε]`. -/
theorem radial_box {k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) (hd : d ≤ 2 * k - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ ∀ y ∈ Icc a b,
      (∃ ν, AtMostPoints ν k ∧ (∀ᵐ t : ℝ≥0 ∂(ν : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
        Realizes ν S y) ∧
      ∃ ν, HasSmoothDensity ν ε ∧ Realizes ν S y :=
  independent hk hS hi hd hε

/-- **Infinite interpolation.** Let `1 ≥ s 0 > s 1 > ⋯` tend to `r ≥ 0` and let `ε > 0`. There are
closed intervals of positive length in `(1, 1 + ε)` such that any choice of values `y j` in them is
the sequence of gauge values at the directions `s j` of one limit shape. The gauge is one exactly
at the directions from `0` to `r`. The law is supported in `[1, 1 + ε]` and depends continuously on
`y`, and the shapes form a closed copy of the product of the intervals, a Hilbert cube. -/
theorem infinite_interpolation {s : ℕ → ℝ} {r ε : ℝ} (hs : s 0 ≤ 1) (ha : StrictAnti s)
    (hr : Tendsto s atTop (𝓝 r)) (h0 : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1 + ε) ∧
      ∃ (ν : (∀ j, Icc (lo j) (hi j)) → ProbabilityMeasure ℝ≥0)
        (K : (∀ j, Icc (lo j) (hi j)) → NonemptyCompacts Plane),
        Continuous ν ∧ IsClosedEmbedding K ∧ ∀ y, IsLimitShape (ν y) (K y) ∧
          (∀ᵐ t : ℝ≥0 ∂(ν y : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
          (∀ j, gauge (K y : Set Plane) (sectorPoint (s j)) = y j) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, gauge (K y : Set Plane) (sectorPoint t) = 1 ↔ t ≤ r :=
  interpolation hs ha hr h0 hε

/-- **A shape that needs infinite support.** Some law concentrated on rational numbers in `[1, 2]`
has a limit shape `K` such that, for every finitely supported law, admissible or not, the rescaled
sets almost surely do not converge to `K`. -/
theorem infinite_support :
    ∃ (ν : ProbabilityMeasure ℝ≥0) (K : Set Plane), IsLimitShape ν K ∧
      (∀ᵐ t ∂(ν : Measure ℝ≥0), t ∈ Icc (1 : ℝ≥0) 2 ∧ ∃ q : ℚ, (q : ℝ) = t) ∧
      ∀ (μ : ProbabilityMeasure ℝ≥0) (k : ℕ), AtMostPoints μ k →
        ∀ᵐ w ∂environment μ, ¬ConvergesTo w K :=
  infinitelyMany

end FirstPassageShapes

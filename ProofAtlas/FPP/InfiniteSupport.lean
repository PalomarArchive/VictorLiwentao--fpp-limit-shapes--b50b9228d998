module

public import ProofAtlas.FPP.StageAvoidance
public import ProofAtlas.FPP.StagePolygon
public import ProofAtlas.FPP.StageTV

/-!
# A computable limit shape with no finite-law realization

The two executable functions return a finite rational quantile table
and a finite list of rational points whose convex hull approximates
the body. The law is concentrated on rational values in [1,2].
-/

@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

/-- The rational quantile intervals of an approximating law. -/
def approximateLaw (ε : ℚ) (hε : 0 < ε) : Code :=
  (stage (depth (ε/2) (half_pos hε))).code

/-- A rational polygon, represented by a finite generating set for its convex hull. -/
def approximateBody (ε : ℚ) (hε : 0 < ε) : Finset (ℚ × ℚ) :=
  stagePolygon (stage (depth (ε/2) (half_pos hε))) (ε/2) (half_pos hε)

theorem approximateLaw_valid (ε : ℚ) (hε : 0 < ε) :
    valid (approximateLaw ε hε) 1 := (stage _).ok

theorem approximateLaw_error (ε : ℚ) (hε : 0 < ε) :
    tvDist law.val.toMeasure (edgeLaw (X (approximateLaw ε hε))).val.toMeasure < (ε:ℝ) := by
  let n := depth (ε/2) (half_pos hε)
  have ht := tvDist_of_mismatch F_bounded (X_bounded (stage n).ok)
    (mismatch n) (mul_nonneg (by norm_num) (b_pos n).le)
  have hd : 2*b n < (ε:ℝ)/2 := by simpa [n,b] using depth_spec (ε/2) (half_pos hε)
  exact lt_of_le_of_lt ht (by linarith)

theorem approximateLaw_events (ε : ℚ) (hε : 0 < ε) (S : Set ℝ≥0) (hs : MeasurableSet S) :
    |(law.val S : ℝ) - ((edgeLaw (X (approximateLaw ε hε))).val S : ℝ)| < (ε:ℝ)/2 := by
  let n := depth (ε/2) (half_pos hε)
  have ht := tv_of_mismatch F_bounded (X_bounded (stage n).ok)
    (mismatch n) (mul_nonneg (by norm_num) (b_pos n).le) S hs
  exact lt_of_le_of_lt ht (by simpa [n,b] using depth_spec (ε/2) (half_pos hε))

theorem approximateBody_nonempty (ε : ℚ) (hε : 0 < ε) :
    (rationalHull (approximateBody ε hε)).Nonempty := stagePolygon_nonempty _ _ _

theorem approximateBody_error (ε : ℚ) (hε : 0 < ε) :
    hausdorffDist (rationalHull (approximateBody ε hε)) body < (ε:ℝ) := by
  let n := depth (ε/2) (half_pos hε)
  let A : NonemptyCompacts Plane := ⟨⟨rationalHull (approximateBody ε hε),rationalHull_compact _⟩,
    approximateBody_nonempty ε hε⟩
  let B := compactShape (edgeLaw (f n))
  have hab : dist A B ≤ (ε:ℝ)/2 := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    have hx := stagePolygon_error (stage n) (ε/2) (half_pos hε)
    rw [Rat.cast_div,Rat.cast_ofNat] at hx
    exact hx
  have hbc : dist B (compactShape law) ≤ 2*b n := by
    rw [dist_comm]
    exact F_bounded.shape_dist (X_bounded (stage n).ok)
      (mul_nonneg (by norm_num) (b_pos n).le) (uniform n)
  have hd : 2*b n < (ε:ℝ)/2 := by simpa [n,b] using depth_spec (ε/2) (half_pos hε)
  change dist A (compactShape law) < _
  exact (dist_triangle _ B _).trans_lt (by linarith)

/-- Theorem 1.4. The universal competitor statement includes finite
laws with arbitrary nonnegative real locations, probabilities and mass at zero. -/
theorem computable_infinite_support :
    IsCompact body ∧ Convex ℝ body ∧ body = limitShape law ∧
    (∀ᵐ t ∂law.val.toMeasure, t ∈ Icc (1:ℝ≥0) 2 ∧ ∃ q : ℚ, (q:ℝ) = t) ∧
    (∀ᵐ w ∂field law.val, ShapeInclusions body w) ∧
    (∀ (ν : ProbabilityMeasure ℝ≥0) (k : ℕ), FewAtoms ν k →
      ∀ᵐ w ∂field ν, ¬ShapeInclusions body w) ∧
    ∀ ε : ℚ, ∀ hε : 0 < ε,
      valid (approximateLaw ε hε) 1 ∧
      tvDist law.val.toMeasure (edgeLaw (X (approximateLaw ε hε))).val.toMeasure < (ε:ℝ) ∧
      (rationalHull (approximateBody ε hε)).Nonempty ∧
      hausdorffDist (rationalHull (approximateBody ε hε)) body < (ε:ℝ) :=
  ⟨body_compact,limitShape_convex law,rfl,law_rational,body_limit,all_finite_fail,
    fun ε hε => ⟨approximateLaw_valid ε hε,approximateLaw_error ε hε,
      approximateBody_nonempty ε hε,approximateBody_error ε hε⟩⟩

end ProofAtlas.FPP.Exclusion

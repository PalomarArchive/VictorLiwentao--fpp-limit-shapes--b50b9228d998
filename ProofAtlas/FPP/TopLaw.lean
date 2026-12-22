module

public import ProofAtlas.FPP.SprinkleLaw

/-! # Initial and final layers in the comparison of the right edge -/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Oriented.Sprinkling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem top_zero (p q : ℝ≥0) (n : ℕ) (w : Environment) :
    top p q n 0 w = right n 0 (sample q w) := by
  refine right_congr 0 ?_
  intro e he
  exact ite_eq_left he.1

theorem top_final (p q : ℝ≥0) (n : ℕ) (w : Environment) :
    top p q n n w = right n 0 (sample p w) := by
  refine right_congr 0 ?_
  intro e he
  exact ite_eq_right he.2

theorem mixed_measurable (p q : ℝ≥0) (t : ℕ) : Measurable (mixed p q t) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ future t
  · simpa only [Function.comp_def,mixed,ite_eq_left h] using
      (measurable_pi_apply e).comp (sample_measurable q)
  · simpa only [Function.comp_def,mixed,ite_eq_right h] using
      (measurable_pi_apply e).comp (sample_measurable p)

theorem top_int (p q : ℝ≥0) (n t : ℕ) :
    Integrable (fun w => (top p q n t w : ℝ)) (field urn) := by
  have hm : Measurable (fun w => (top p q n t w : ℝ)) :=
    by have := mixed_measurable p q t; unfold top; fun_prop
  refine Integrable.mono' (integrable_const (n:ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have hl : (0:ℤ) ≤ top p q n t w := by simpa [top] using right_floor n 0 (mixed p q t w)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ top p q n t w by exact_mod_cast hl)]
  unfold top
  exact_mod_cast right_le n 0 (mixed p q t w)

theorem top_expect {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    (∫ w, (right n 0 (sample p w) : ℝ) ∂field urn) =
      ∫ w, (right n 0 w : ℝ) ∂field (twoPoint p).val :=
  (sample_law hp).integral_comp (f := fun w => (right n 0 w : ℝ))
    (by fun_prop)

end ProofAtlas.FPP.Lattice.Oriented.Sprinkling

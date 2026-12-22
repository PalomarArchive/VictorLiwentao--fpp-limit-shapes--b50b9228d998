module

public import ProofAtlas.FPP.PathTilt
public import ProofAtlas.FPP.TwoPoint

/-! # Explicit one-edge estimates for the three-direction example -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

open Real (exp)
open PathTilt

theorem two_laplace {q : ℝ≥0} (hq : q ≤ 1) (t : ℝ) :
    (∫ x, factor t x ∂(twoPoint (1-q)).val.toMeasure) =
      exp (-t) * ((1 - (q:ℝ)) + q*exp (-t)) := by
  let p := 1-q
  let A := Iic (p:ℝ)
  have hm : MeasurableSet A := measurableSet_Iic
  have he : factor t ∘ twoWeight p =
      fun x => exp (-t) * exp (-t) + A.indicator (fun _ => exp (-t) - exp (-t)*exp (-t)) x := by
    ext x
    by_cases h : x ≤ (p:ℝ)
    · rw [indicator_of_mem (show x ∈ A from h)]
      simp [twoWeight,h,factor]
    rw [indicator_of_notMem (show x ∉ A from h)]
    simp [twoWeight,h,factor,← Real.exp_add,mul_two]
  have hp : Rounding.uniform.real A = 1 - (q:ℝ) := by
    rw [Measure.real,Rounding.uniform_le (show p ≤ 1 from tsub_le_self),ENNReal.coe_toReal]
    simp [p,NNReal.coe_sub hq]
  rw [← (hasLaw_twoWeight p).integral_comp (factor_continuous _).aestronglyMeasurable,he]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,hp,smul_eq_mul]
  ring

theorem dyadic_decay (n : ℕ) : exp (-(n:ℝ)) ≤ (2:ℝ)⁻¹^n := by
  rw [Real.exp_neg,← mul_one (n:ℝ),Real.exp_nat_mul,inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) n

theorem two_test {q : ℝ≥0} (hq : q ≤ 1) {t : ℝ} (ht : 0 < t)
    (h : exp (-t) ≤ (q:ℝ)/16) :
    (∫ x, factor t x ∂(twoPoint (1-q)).val.toMeasure) *
      (exp (t+q/8) + exp (-(t+q/8)) + 2) ≤ 1 := by
  rw [two_laplace hq]
  have hq' : (q:ℝ) ≤ 1 := by exact_mod_cast hq
  have ha : (1 - (q:ℝ)) + q*exp (-t) ≤ 1 - (q:ℝ)/2 := by
    linarith [mul_le_of_le_one_left (Real.exp_pos (-t)).le hq', NNReal.coe_nonneg q]
  let b := exp ((q:ℝ)/8)
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hc : exp (-(t+q/8)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith [NNReal.coe_nonneg q])
  have hf : exp (-t) * exp (t+q/8) = b := by rw [← Real.exp_add,neg_add_cancel_left]
  have hd : (1-(q:ℝ)/8) * b ≤ 1 := by
    have h' := Real.add_one_le_exp (-((q:ℝ)/8))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (by positivity)] at h'
    unfold b
    linarith
  calc
    _ = ((1 - (q:ℝ)) + q*exp (-t)) *
          (b + exp (-t) * (exp (-(t+q/8)) + 2)) := by rw [← hf]; ring
    _ ≤ (1 - (q:ℝ)/2) * (b + 3 * exp (-t)) := by
      apply mul_le_mul ha _ (by unfold b; positivity) (by linarith)
      linarith [mul_le_of_le_one_right (Real.exp_pos (-t)).le hc]
    _ ≤ (1 - (q:ℝ)/8) * b := by
      linarith [mul_nonneg (NNReal.coe_nonneg q) (Real.exp_pos (-t)).le,
        le_mul_of_one_le_right (NNReal.coe_nonneg q) hb,NNReal.coe_nonneg q]
    _ ≤ 1 := hd

def Q : ℝ≥0 := 1 - (2:ℝ≥0)⁻¹^60
def P : ℝ≥0 := 1 - (2:ℝ≥0)⁻¹^9
def interiorSpeed : ℝ := 1 - 2/(2^20:ℝ)

theorem axis_excess :
    1 + (2:ℝ)⁻¹^72 ≤ lawTime (twoPoint Q) (diamondPoint 1) := by
  have ht := two_test (q := (2:ℝ≥0)⁻¹^60)
    (pow_le_one₀ zero_le (by norm_num)) (by positivity : 0 < (↑(72:ℕ):ℝ))
    ((dyadic_decay 72).trans (by norm_num))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ↑(72:ℕ))).mp
  exact le_trans (by norm_num [diamondPoint]) (law_lower (twoPoint Q) (by positivity) ht _)

theorem near_excess :
    1 + (2:ℝ)⁻¹^20 ≤ lawTime (twoPoint P) (diamondPoint interiorSpeed) := by
  have ht := two_test (q := (2:ℝ≥0)⁻¹^9)
    (pow_le_one₀ zero_le (by norm_num)) (by positivity : 0 < (↑(20:ℕ):ℝ))
    ((dyadic_decay 20).trans (by norm_num))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ↑(20:ℕ))).mp
  exact le_trans (by norm_num [diamondPoint,interiorSpeed])
    (law_lower (twoPoint P) (by positivity) ht _)

end Examples

end ProofAtlas.FPP.Lattice

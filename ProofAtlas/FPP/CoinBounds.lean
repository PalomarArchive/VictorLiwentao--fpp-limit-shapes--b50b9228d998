module

public import ProofAtlas.FPP.Coin

/-! # Strict separation of the two-point example from diamond and square -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

open Real (exp log)
open PathTilt

def tilt : ℝ := 1024 * log (3/2)
def reward : ℝ := tilt * (1 + 3 * (ε : ℝ) / 8)

theorem tilt_pos : 0 < tilt :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem tilt_integral :
    (∫ x, factor tilt x ∂coin.val.toMeasure) = 5/6 * exp (-tilt) := by
  rw [coin_integral _ (factor_continuous _).measurable]
  have he : -tilt * ((1 + ε : ℝ≥0) : ℝ) = -tilt + -log (3/2) := by
    norm_num [ε,tilt]
    ring
  simp only [factor,NNReal.coe_one,mul_one,he, Real.exp_add]
  rw [Real.exp_neg (log _),Real.exp_log (by norm_num)]
  ring

theorem tilt_passes :
    (∫ x, factor tilt x ∂coin.val.toMeasure) * (exp reward + exp (-reward) + 2) ≤ 1 := by
  have h₁ : exp (-tilt) ≤ 1/125 := by
    have h : (0:ℝ) < log (3/2) := Real.log_pos (by norm_num)
    refine le_trans (b := exp (↑(12:ℕ) * -log (3/2))) (Real.exp_le_exp.mpr ?_) ?_
    · unfold tilt; norm_num; linarith
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have h₂ : exp (-reward) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg tilt_pos.le (by positivity)))
  have h₃ : exp (-tilt) * exp reward ≤ 7/6 := by
    rw [← Real.exp_add]
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(-tilt+reward) = ↑(3:ℕ)*log (3/2) by
      norm_num [reward,ε,tilt]; ring,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  rw [tilt_integral]
  linarith only [h₁,h₃,mul_le_of_le_one_right (Real.exp_pos _).le h₂
    (a := exp (-tilt))]

theorem coin_axis_lower : 1 + 3 * (ε:ℝ)/8 ≤ lawTime coin (1,0) := by
  apply (mul_le_mul_iff_right₀ tilt_pos).mp
  simpa only [mul_one,reward] using law_lower coin tilt_pos tilt_passes (1,0)

theorem coin_axis_upper : lawTime coin (1,0) ≤ 1 + (ε:ℝ) := by
  have h := lawTime_compare (a := (1+ε)⁻¹) flip_measurable measurable_const
    hasLaw_coin (hasLaw_one fair)
    (ae_of_all _ fun i => by
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact (flip_bound i).2)
      (1,0)
  rw [lawTime_unit,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_one,inv_mul_le_iff₀ (by positivity)] at h
  simpa [oneNorm] using h

theorem coin_diag_lower : 2 ≤ lawTime coin (1,1) := by
  have h := lawTime_mono measurable_const flip_measurable (hasLaw_one fair) hasLaw_coin
    (ae_of_all _ fun i => (flip_bound i).1) (1,1)
  norm_num [lawTime_unit,oneNorm] at h
  exact h

def sides : Fin 4 → Bond :=
  ![s(0,(1,0)),s((1,0),(1,1)),s(0,(0,1)),s((0,1),(1,1))]

theorem sides_injective : Function.Injective sides := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def minSides (u : Fin 4 → Bool) : ℝ := min
  (↑(flipCost (u 0)) + ↑(flipCost (u 1))) (↑(flipCost (u 2)) + ↑(flipCost (u 3)))

def fourBools : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

abbrev fourFair := Measure.pi (fun _ : Fin 4 => fair)

theorem minSides_integral :
    (∫ u, minSides u ∂fourFair) = 2 + 5 * (ε:ℝ) / 8 := by
  rw [integral_fintype .of_finite,
    Fintype.sum_equiv fourBools _
      (fun i => (1:ℝ)/16 * minSides (fourBools.symm i)) (fun u => by
        rw [Equiv.symm_apply_apply,smul_eq_mul,Measure.real,fourFair,Measure.pi_singleton]
        norm_num [fair_singleton])]
  have he (i : Bool × Bool × Bool × Bool) :
      minSides (fourBools.symm i) = min
        ((flipCost i.1 : ℝ) + flipCost i.2.1)
        ((flipCost i.2.2.1 : ℝ) + flipCost i.2.2.2) := rfl
  norm_num [Fintype.sum_prod_type,he,flipCost,ε,min_def]

theorem sides_law : HasLaw (fun w => w ∘ sides) fourFair (draws fair) := by
  have h := iIndepFun_infinitePi (P := fun _ : Bond => fair) (X := fun _ => id)
    (fun _ => measurable_id)
  exact (h.precomp sides_injective).hasLaw_pi (μ := fun _ => fair)
    (fun i => (measurePreserving_eval_infinitePi (fun _ : Bond => fair) (sides i)).hasLaw)

theorem diag_two_paths (w : Bond → Bool) :
    travel (1,1) (flipCost ∘ w) ≤ minSides (w ∘ sides) := by
  have h (z : Vertex) (hz : radius z ≤ 1) (ha : taxicab 0 z = 1)
      (ha' : taxicab z (1,1) = 1) :
      travel (1,1) (flipCost ∘ w) ≤
        (flipCost (w s(0,z)) : ℝ) + (flipCost (w s(z,(1,1))) : ℝ) := by
    rw [← NNReal.coe_add]
    exact NNReal.coe_le_coe.mpr (passageTime_le (b := 1)
      ((Trip.step (by decide) hz ha).append (Trip.step hz (by decide) ha')))
  exact le_min (h (1,0) (by decide) (by decide) (by decide))
    (h (0,1) (by decide) (by decide) (by decide))

theorem coin_diag_upper : lawTime coin (1,1) ≤ 2 + 5 * (ε:ℝ)/8 := by
  let z : Vertex := (1,1)
  have he : (1,1) = point z := by simp [point,z]
  rw [he, ← minSides_integral]
  have h := field_law flip_measurable hasLaw_coin
  have hi := travel_integrable_admissible coin z
  have hj : Integrable minSides fourFair := .of_finite
  refine (lawTime_le_integral coin z).trans ?_
  rw [← h.integral_comp hi.aestronglyMeasurable,← sides_law.integral_comp hj.aestronglyMeasurable]
  exact integral_mono (h.integrable_comp hi) (sides_law.integrable_comp hj) diag_two_paths

theorem coin_separated :
    gauge coinBody (1,0) < gauge coinBody (1,1) ∧
    gauge coinBody (1,1) < 2 * gauge coinBody (1,0) := by
  rw [coinBody,gauge_limitShape,gauge_limitShape]
  have hl := coin_axis_lower
  have hu := coin_diag_upper
  have h := coin_axis_upper
  norm_num [ε] at hl hu h
  constructor <;> linarith [coin_diag_lower]

end Examples

end ProofAtlas.FPP.Lattice

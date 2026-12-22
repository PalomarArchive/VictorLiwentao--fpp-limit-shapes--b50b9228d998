module

public import ProofAtlas.FPP.RayBlocks
public import Mathlib.Probability.Moments.Variance

/-!
# A variance estimate for straight lattice segments

Radius-three boxes with centers separated by more than six have independent
costs. Each center has at most thirteen potentially nonzero covariances in
a row. The resulting bound is summable on geometric scales.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : Vertex}

theorem boxCost_sq (ν : normalizedLaws) (hd : radius d = 1) (u : Vertex) :
    MemLp (boxCost 3 d u) 2 (field ν.val) ∧
    variance (boxCost 3 d u) (field ν.val) ≤ 1458 ^ 2 := by
  have hb : radius d + 2 ≤ 3 := by omega
  let f := fun w => boxTime 3 d (shift u w) ^ 2
  have h : Measurable (fun w => boxTime 3 d w ^ 2) :=
    (boxTime_continuous hb).measurable.pow_const _
  have hf : Measurable f := h.comp (shift_measurePreserving ν.val u).measurable
  have h2 : (∫⁻ w, (f w : ℝ≥0∞) ∂field ν.val) ≤ 1458 ^ 2 := by
    refine ((shift_measurePreserving ν.val u).lintegral_comp h.coe_nnreal_ennreal).trans_le ?_
    simpa [hd] using boxTime_secondMoment ν.property (field_eval ν.val) (field_indep ν.val) d hb
  have hf' : Integrable (fun w => (f w : ℝ)) (field ν.val) :=
    ⟨hf.coe_nnreal_real.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofNNReal.mpr (h2.trans_lt (by finiteness))⟩
  have hm := (boxCost_integrable ν u hb).aestronglyMeasurable
  constructor
  · apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [f, NNReal.coe_pow, boxCost] using hf'
  · refine (variance_le_expectation_sq hm).trans ?_
    have he : (∫ w, (f w : ℝ) ∂field ν.val) ≤ 1458 ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => NNReal.coe_nonneg _)
        hf'.aestronglyMeasurable]
      simpa using ENNReal.toReal_mono (by finiteness) h2
    simpa only [Pi.pow_apply, boxCost, f, NNReal.coe_pow] using he

theorem boxCost_mean_le (ν : normalizedLaws) (hd : radius d = 1) (u : Vertex) :
    (∫ w, boxCost 3 d u w ∂field ν.val) ≤ 1458 := by
  have hb : radius d + 2 ≤ 3 := by omega
  rw [boxCost_integral ν _ hb, finiteMean_eq ν hb]
  simpa [hd] using ENNReal.toReal_mono (by finiteness) (boxTime_lintegral_le ν hb)

private theorem row_dist (hd : radius d = 1) (u : Vertex) {i j : ℕ} (h : j ∉ Finset.Icc (i-6) (i+6)) :
    2 * 3 < radius ((u + i • d) - (u + j • d)) := by
  rw [add_sub_add_left_eq_sub]
  simp only [Finset.mem_Icc] at h
  have hsub (a b : ℕ) (hab : b ≤ a) : a • d - b • d = (a-b) • d :=
    sub_eq_iff_eq_add.mpr (by rw [← add_smul, Nat.sub_add_cancel hab])
  rcases le_total j i with hji | hij
  · rw [hsub _ _ hji, radius_nsmul, hd, mul_one]
    omega
  · rw [show radius (i • d - j • d) = radius (j • d - i • d) by simp [radius]; omega,
      hsub _ _ hij, radius_nsmul, hd, mul_one]
    omega

theorem row_variance (ν : normalizedLaws) (hd : radius d = 1) (u : Vertex) (n : ℕ) :
    variance (fun w => ∑ j ∈ Finset.range n, boxCost 3 d (u+j • d) w) (field ν.val)
      ≤ n * (13 * 1458 ^ 2) := by
  let X := fun j : ℕ => boxCost 3 d (u+j • d)
  have hl (j) : MemLp (X j) 2 (field ν.val) := (boxCost_sq ν hd _).1
  have hv (j) : variance (X j) (field ν.val) ≤ 1458^2 := (boxCost_sq ν hd _).2
  have hcov (i j) : covariance (X i) (X j) (field ν.val) ≤
      if j ∈ Finset.Icc (i-6) (i+6) then 1458^2 else 0 := by
    split
    · have h := variance_nonneg (X i - X j) (field ν.val)
      rw [variance_sub (hl i) (hl j)] at h
      linarith [hv i, hv j]
    next h =>
      have hind : IndepFun (X i) (X j) (field ν.val) :=
        boxCost_indep ν (by omega) (row_dist hd u h)
      exact (hind.covariance_eq_zero (hl i) (hl j)).le
  have hs (i) : (∑ j ∈ Finset.range n, covariance (X i) (X j) (field ν.val)) ≤
      13 * 1458 ^ 2 := by
    refine (Finset.sum_le_sum (fun j _ => hcov i j)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    have hc := Finset.card_le_card (show
        (Finset.range n).filter (· ∈ Finset.Icc (i-6) (i+6)) ⊆ Finset.Icc (i-6) (i+6) from
        fun _ hj => (Finset.mem_filter.mp hj).2)
    rw [Nat.card_Icc] at hc
    exact_mod_cast (hc.trans (by omega : i+6+1-(i-6) ≤ 13))
  rw [variance_fun_sum' (s := Finset.range n) (X := X) (fun j _ => hl j)]
  exact (Finset.sum_le_sum (fun i _ => hs i)).trans_eq (by simp)

theorem row_tail (ν : normalizedLaws) (hd : radius d = 1) (u : Vertex) {n : ℕ} (hn : 0 < n) :
    field ν.val {w | 3000 * (n : ℝ) < ∑ j ∈ Finset.range n, boxCost 3 d (u + j • d) w} ≤
      100 / (n : ℝ≥0∞) := by
  let X := fun j : ℕ => boxCost 3 d (u+j • d)
  let S := fun w => ∑ j ∈ Finset.range n, X j w
  have hl (j) : MemLp (X j) 2 (field ν.val) := (boxCost_sq ν hd _).1
  have hs : MemLp S 2 (field ν.val) := memLp_finsetSum _ (fun j _ => hl j)
  have hm : (∫ w, S w ∂field ν.val) ≤ n * 1458 := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => (hl i).integrable (by norm_num))]
    exact (Finset.sum_le_sum (fun j _ => boxCost_mean_le ν hd (u+j • d))).trans_eq (by simp)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have htail := meas_ge_le_variance_div_sq hs (show 0 < 1500 * (n:ℝ) by positivity)
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro w hw
    change 3000 * (n:ℝ) < S w at hw
    simp only [Set.mem_ofPred_eq]
    apply le_trans _ (le_abs_self _)
    linarith
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 100),
      ← ENNReal.ofReal_div_of_pos hp]
    apply ENNReal.ofReal_mono
    refine (div_le_div_of_nonneg_right (row_variance ν hd u n) (sq_nonneg _)).trans ?_
    field_simp
    norm_num

end ProofAtlas.FPP.Lattice

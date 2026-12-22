module

public import ProofAtlas.FPP.GridCrossing

/-!
# Uniform control along a short grid segment

Consecutive passage costs may be highly dependent. The second-moment
estimate uses Cauchy–Schwarz, keeping this dependence unrestricted.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {n j : ℕ} {u d : Vertex}

theorem shift_comp (u d : Vertex) (w : Bond → ℝ≥0) :
    shift d (shift u w) = shift (u+d) w := by
  funext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    change w s(u+(d+x),u+(d+y)) = w s((u+d)+x,(u+d)+y)
    rw [add_assoc, add_assoc]

theorem passage_increment (u d : Vertex) (w : Bond → ℝ≥0) :
    |(passageTime (u+d) w : ℝ) - passageTime u w| ≤ passageTime d (shift u w) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := NNReal.coe_le_coe.mpr (passageTime_add u d w)
    rw [NNReal.coe_add] at h
    linarith only [h]
  · have hr := passageTime_reverse_le d (shift (u+d) w)
    rw [shift_comp, add_neg_cancel_right] at hr
    have h := passageTime_add (u+d) (-d) w
    rw [add_neg_cancel_right] at h
    have hb := NNReal.coe_le_coe.mpr (h.trans (add_le_add_right hr _))
    rw [NNReal.coe_add] at hb
    linarith only [hb]

/-- Sum of the infimal one-step costs along a straight grid segment. -/
noncomputable def stripCost (n : ℕ) (u d : Vertex) (w : Bond → ℝ≥0) : ℝ≥0 :=
  ∑ j ∈ Finset.range n, passageTime d (shift (u + j • d) w)

theorem stripCost_measurable (n : ℕ) (u d : Vertex) : Measurable (stripCost n u d) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact (passageTime_upperSemicontinuous d).measurable.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem stripCost_bounds (hj : j ≤ n) (u d : Vertex) (w : Bond → ℝ≥0) :
    |(passageTime (u + j • d) w : ℝ) - passageTime u w| ≤ stripCost n u d w := by
  have hm : stripCost j u d w ≤ stripCost n u d w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => zero_le)
  apply le_trans _ (NNReal.coe_le_coe.mpr hm)
  clear hm hj
  induction j with
  | zero => simp [stripCost]
  | succ j ih =>
    rw [stripCost, Finset.sum_range_succ, NNReal.coe_add, succ_nsmul, ← add_assoc, add_comm
      ((∑ k ∈ Finset.range j, passageTime d (shift (u+k • d) w) : ℝ≥0) : ℝ)]
    exact (abs_sub_le _ _ _).trans (add_le_add (passage_increment (u+j • d) d w) ih)

theorem stripCost_secondMoment (ν : normalizedLaws) (n : ℕ) (u : Vertex) (hd : radius d = 1) :
    (∫⁻ w, ↑(stripCost n u d w ^ 2) ∂field ν.val) ≤ ((n : ℝ≥0∞) * 1458) ^ 2 := by
  let f (j : ℕ) (w : Bond → ℝ≥0) := passageTime d (shift (u+j • d) w)
  let g (j : ℕ) (w : Bond → ℝ≥0) := (↑(f j w ^ 2) : ℝ≥0∞)
  have hm : Measurable (fun w => (↑(passageTime d w ^ 2) : ℝ≥0∞)) :=
    ((passageTime_upperSemicontinuous d).measurable.pow_const _).coe_nnreal_ennreal
  have hg (j : ℕ) : Measurable (g j) :=
    hm.comp (shift_measurePreserving ν.val (u+j • d)).measurable
  have hle (j : ℕ) : (∫⁻ w, g j w ∂field ν.val) ≤ 1458 ^ 2 := by
    have hcomp := (shift_measurePreserving ν.val (u+j • d)).lintegral_comp hm
    exact hcomp.trans_le (by simpa [hd] using passageTime_secondMoment ν.property d)
  calc
    _ ≤ ∫⁻ w, n * ∑ j ∈ Finset.range n, g j w ∂field ν.val := by
      apply lintegral_mono
      intro w
      have h : (∑ j ∈ Finset.range n, f j w) ^ 2 ≤
          (n : ℝ≥0) * ∑ j ∈ Finset.range n, f j w ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
          (fun _ => (1 : ℝ≥0)) (fun j => f j w)
      have h' := ENNReal.coe_le_coe.mpr h
      rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.ofNNReal_finsetSum] at h'
      exact h'
    _ = (n : ℝ≥0∞) * ∑ j ∈ Finset.range n, ∫⁻ w, g j w ∂field ν.val := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun j _ => hg j)]
    _ ≤ n * ∑ _ ∈ Finset.range n, (1458 : ℝ≥0∞) ^ 2 :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => hle j) _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_pow,
      sq (n : ℝ≥0∞)]

theorem stripCost_tail (ν : normalizedLaws) (hn : 0 < n) (u : Vertex) (hd : radius d = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (field ν.val).real {w | ε * n < stripCost n u d w} ≤ (1458 / ε)^2 := by
  let B := ε * n
  have hB : 0 < B := mul_pos hε (Nat.cast_pos.mpr hn)
  have hm := ((stripCost_measurable n u d).pow_const 2).coe_nnreal_ennreal
  have hsub : {w | ε * n < stripCost n u d w} ⊆
      {w | ENNReal.ofReal (B^2) ≤ ↑(stripCost n u d w ^ 2)} := by
    intro w hw
    have hle : B ≤ (stripCost n u d w : ℝ) := le_of_lt hw
    simpa only [Set.mem_ofPred_eq, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_mono (pow_le_pow_left₀ hB.le hle 2)
  have hp := (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (B^2))).trans
    (stripCost_secondMoment ν n u hd)
  have hh := ENNReal.toReal_mono (by finiteness) hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hh
  apply (measureReal_mono hsub).trans
  rw [measureReal_def, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hB)]
  apply hh.trans
  unfold B
  field_simp
  exact le_rfl

end ProofAtlas.FPP.Lattice

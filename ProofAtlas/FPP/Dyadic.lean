module

public import ProofAtlas.FPP.Corridors

/-!
# Second moment control of the short connectors

At scale 2^k there can be 4^k endpoints. Their union bound is summable
because for any fixed squared passage time X, the sum of powers 4^k
below X is at most 2X.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Filter Finset
open scoped ENNReal NNReal

theorem geom_four_le (k : ℕ) :
    ∑ i ∈ range (k+1), (4:ℝ≥0∞)^i ≤ 2 * 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    rw [pow_succ', ← add_mul, ← mul_assoc]
    exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) + 4 ≤ 2*4) _

theorem sum_below (x : ℝ≥0∞) :
    (∑' k : ℕ, if 4^k < x then (4:ℝ≥0∞)^k else 0) ≤ 2*x := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : 4^n < x
    · refine le_trans ?_ ((geom_four_le n).trans (mul_le_mul_right hn.le _))
      apply sum_le_sum
      intro i _
      split <;> simp
    rw [sum_range_succ, ite_eq_right hn, add_zero]
    exact ih

theorem tail_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hm : Measurable X) :
    (∑' k : ℕ, (4:ℝ≥0∞)^k * μ {w | 4^k < X w}) ≤ 2 * ∫⁻ w, X w ∂μ := by
  let f (k : ℕ) := {w | 4^k < X w}.indicator (fun _ => (4:ℝ≥0∞)^k)
  have hs (k : ℕ) : MeasurableSet {w | 4^k < X w} := measurableSet_lt measurable_const hm
  have hf (k : ℕ) : Measurable (f k) := measurable_const.indicator (hs k)
  have he (k : ℕ) : (4:ℝ≥0∞)^k * μ {w | 4^k < X w} = ∫⁻ w, f k w ∂μ :=
    (lintegral_indicator_const (hs k) _).symm
  simp_rw [he]
  rw [← lintegral_tsum (fun i => (hf i).aemeasurable), ← lintegral_const_mul 2 hm]
  apply lintegral_mono
  intro w
  refine le_trans (le_of_eq (tsum_congr fun k => ?_)) (sum_below (X w))
  by_cases h : 4^k < X w <;> simp [f, h]

def connEvent (n : ℕ) (u : Vertex) := {w : Environment | (n:ℝ) < travel offset (shift u w)}

def connProb (ν : normalizedLaws) (n : ℕ) := field ν.val {w | (n:ℝ) < travel offset w}

theorem conn_measure (ν : normalizedLaws) (n : ℕ) (u : Vertex) :
    field ν.val (connEvent n u) = connProb ν n :=
  (shift_measurePreserving ν.val u).measure_preimage
    (measurableSet_lt measurable_const (travel_measurable offset)).nullMeasurableSet

theorem conn_sum (ν : normalizedLaws) :
    (∑' k : ℕ, (4:ℝ≥0∞)^k * connProb ν (2^k)) ≠ ∞ := by
  let X (w : Environment) : ℝ≥0∞ := ↑(passageTime offset w ^ 2)
  have hm : Measurable X :=
    ((passageTime_upperSemicontinuous offset).measurable.pow_const _).coe_nnreal_ennreal
  have he (k : ℕ) : connProb ν (2^k) = field ν.val {w | 4^k < X w} := by
    unfold connProb
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, X, travel]
    have ht : (4:ℝ≥0∞)^k = ↑(((2^k : ℕ) : ℝ≥0)^2) := by
      push_cast
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [ht, ENNReal.coe_lt_coe, pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide)]
    exact_mod_cast Iff.rfl
  simp_rw [he]
  refine ne_top_of_le_ne_top ?_ ((tail_tsum (μ := field ν.val) hm).trans
    (mul_le_mul_right (passageTime_secondMoment ν.property offset) _))
  finiteness

end ProofAtlas.FPP.Lattice

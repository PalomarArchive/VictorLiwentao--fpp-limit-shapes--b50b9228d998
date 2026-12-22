module

public import ProofAtlas.FPP.TopLaw
public import ProofAtlas.FPP.EndLaw
public import ProofAtlas.FPP.ThresholdLip

/-!
# A Lipschitz estimate for the directional contact threshold

Change independent open probabilities one time layer at a time from the
terminal layer back to the origin. Each layer pays at least (q−p) times
the probability of a positive first coordinate at the old parameter.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProofAtlas.FPP.Lattice
namespace Oriented.Sprinkling

variable {p q : ℝ≥0} {t n : ℕ}

theorem pos_bound (h : p ≤ q) (hq : q ≤ 1) (ht : t < n) :
    (field (twoPoint p).val).real {w | 0 < right n 0 w} ≤
      ∑ r ∈ positions t n, (field urn).real (gate p n t r) * chance q n t r := by
  let X := {w | 0 < right n 0 (sample p w)}
  let Y (r : ℤ) := (gate p n t r).indicator (success q n t r)
  have hm : MeasurableSet {w | 0 < right n 0 w} :=
    measurableSet_lt measurable_const (right_measurable ..)
  have hx : MeasurableSet X := hm.preimage (sample_measurable p)
  have hi (r : ℤ) : Integrable (Y r) (field urn) :=
    (success_integral hq (gate_past ..) n r).1
  have he : ∫ w, X.indicator (fun _ => (1:ℝ)) w ∂field urn =
      (field (twoPoint p).val).real {w | 0 < right n 0 w} := by
    rw [integral_indicator_const _ hx,smul_eq_mul,mul_one]
    exact (sample_law (h.trans hq)).measureReal_eq hm
  rw [← he]
  refine le_trans (b := ∫ w, ∑ r ∈ positions t n, Y r w ∂field urn) ?_ ?_
  · apply integral_mono ((integrable_const _).indicator hx)
      (integrable_finsetSum _ (fun r _ => hi r))
    intro w
    let i := right t n (sample p w)
    have hg : w ∈ gate p n t i := rfl
    dsimp only
    rw [Finset.sum_eq_single_of_mem i (right_mem ..)]
    · unfold Y success
      rw [indicator_of_mem hg]
      by_cases hw : w ∈ X
      · rw [indicator_of_mem hw]
        have hp : 0 < top p q n n w := by rw [top_final]; exact hw
        have hz := (hp.trans_le (top_mono h ht)).trans_le
          (top_bound (q := q) ht hg).1
        exact (ite_eq_left hz).ge
      rw [indicator_of_notMem hw]
      split <;> norm_num
    intro j _ hj
    exact indicator_of_notMem (show w ∉ gate p n t j from fun he => hj he.symm) _
  rw [integral_finsetSum _ (fun r _ => hi r)]
  exact le_of_eq (Finset.sum_congr rfl fun r _ => (success_integral hq (gate_past ..) n r).2)

theorem layer_gain (h : p ≤ q) (hq : q ≤ 1) (ht : t < n) :
    ((q:ℝ)-p) * (field (twoPoint p).val).real {w | 0 < right n 0 w} ≤
      (∫ w, (top p q n t w : ℝ) ∂field urn) -
      (∫ w, (top p q n (t+1) w : ℝ) ∂field urn) := by
  let Y (r : ℤ) := (gate p n t r ∩ slot p q t r).indicator (gain q n t r)
  have hi (r : ℤ) : Integrable (Y r) (field urn) :=
    (gain_integral hq (slot_gate_past ..) n r).1
  apply (mul_le_mul_of_nonneg_left (pos_bound h hq ht)
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))).trans
  rw [← integral_sub (top_int ..) (top_int ..)]
  refine le_trans (b := ∫ w, ∑ r ∈ positions t n, Y r w ∂field urn) ?_ ?_
  · rw [integral_finsetSum _ (fun r _ => hi r),Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro r _
    unfold Y
    rw [(gain_integral hq (slot_gate_past ..) n r).2,slot_gate_mass h hq]
    ring
  apply integral_mono (integrable_finsetSum _ (fun r _ => hi r)) ((top_int ..).sub (top_int ..))
  intro w
  let i := right t n (sample p w)
  have hg : w ∈ gate p n t i := rfl
  simp only [Pi.sub_apply]
  rw [Finset.sum_eq_single_of_mem i (right_mem ..)]
  · unfold Y
    by_cases hs : w ∈ slot p q t i
    · rw [indicator_of_mem (show w ∈ gate p n t i ∩ slot p q t i from ⟨hg,hs⟩)]
      unfold gain
      exact_mod_cast top_gain ht h hg hs
    rw [indicator_of_notMem (show w ∉ gate p n t i ∩ slot p q t i from fun he => hs he.2)]
    exact sub_nonneg.mpr (Int.cast_le.mpr (top_mono h (Nat.le_succ t)))
  intro j _ hj
  exact indicator_of_notMem (show w ∉ gate p n t j ∩ slot p q t j from fun he => hj he.1.symm) _

end Oriented.Sprinkling

open Oriented Oriented.Sprinkling

theorem Oriented.sprinkle : Sprinkle := by
  intro p q h hq n
  have he := Finset.sum_le_sum (s := Finset.range n)
    (fun t ht => layer_gain h hq (Finset.mem_range.mp ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub'] at he
  simp_rw [top_zero, top_final, top_expect hq, top_expect (h.trans hq)] at he
  linarith

theorem contactThreshold_lipschitz :
    LipschitzOnWith 1 contactThreshold (Icc (0:ℝ) 1) :=
  contactThreshold_lipschitz_of_sprinkle Oriented.sprinkle

end ProofAtlas.FPP.Lattice

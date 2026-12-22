module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.NormNum

/-!
# Uniform counting of bad starts, Lemma 3.1

The cells of any one color have independent bad events. Different colors
may have arbitrary dependence. A path is counted by the set of its distinct
starting cells, so different paths with the same set need be counted only once.
-/

@[expose] public section

namespace ProofAtlas.FPP

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {C A Ω : Type*} [Fintype A] [Nonempty A]

private theorem pigeonhole (color : C → A) (s : Finset C) {e k : ℕ}
    (h : Fintype.card A * k ≤ e * s.card) :
    ∃ t ⊆ s, k ≤ e * t.card ∧ ∃ a, ∀ i ∈ t, color i = a := by
  classical
  by_contra hn
  have hsmall (a : A) : e * (s.filter fun i => color i = a).card < k := by
    by_contra! h'
    exact hn ⟨_, filter_subset _ s, h', a, fun i hi => (mem_filter.mp hi).2⟩
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hsmall a)
  rw [← mul_sum, sum_card_fiberwise_eq_card_filter s univ color, sum_const, card_univ, smul_eq_mul] at hs
  exact h.not_gt (by simpa using hs)

variable [MeasurableSpace Ω] {P : Measure Ω} {color : C → A}
variable {bad : C → Set Ω} {e k : ℕ}

/-- An upper bound for the event that *all* elements of a monochromatic
subset are bad. The integer `e` is the exponent in (3.1). -/
private theorem all_bad_bound
    (ind : ∀ a, iIndepSet (fun i : {i // color i = a} => bad i.val) P)
    (rare : ∀ i, P (bad i) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ e)
    (s : Finset C) (a : A) (mono : ∀ i ∈ s, color i = a) (large : k ≤ e * s.card) :
    P (⋂ i ∈ s, bad i) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
  let f : ↥s → {i // color i = a} := fun i => ⟨i.val, mono _ i.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun j : {i // color i = a} => j.val) h)
  have hp := ((ind a).precomp hf).meas_biInter univ
  have hsub : (⋂ i ∈ s, bad i) ⊆ ⋂ i ∈ (univ : Finset ↥s), bad (f i).val := by
    refine fun ω h => Set.mem_iInter₂.mpr fun i _ => ?_
    exact Set.mem_iInter₂.mp h i.val i.property
  apply (measure_mono hsub).trans
  simp only [Function.comp_apply] at hp
  rw [hp]
  apply (prod_le_prod (fun i _ => rare (f i).val)).trans
  rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul]
  refine pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr ?_) large
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast Fintype.card_pos (α := A))

/-- Bad starting cells among the distinct cells in `s`. -/
noncomputable def badStarts (bad : C → Set Ω) (s : Finset C) (ω : Ω) : Finset C := by
  classical
  exact s.filter fun i => ω ∈ bad i

/-- The event used for the union bound. Rounding the exponent upwards
can only increase this event compared to the threshold `θk`. -/
def overload (D e k : ℕ) (bad : C → Set Ω) (s : Finset C) : Set Ω :=
  {ω | D * k ≤ e * (badStarts bad s ω).card}

/-- At most `2^k` subsets suffice for one set of up to `k` starts.
There is no additional factor for the choice of a color. -/
theorem overload_bound
    (ind : ∀ a, iIndepSet (fun i : {i // color i = a} => bad i.val) P)
    (rare : ∀ i, P (bad i) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ e)
    (s : Finset C) (hs : s.card ≤ k) :
    P (overload (Fintype.card A) e k bad s) ≤
      2 ^ k * ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
  classical
  let packet (t : Finset C) : Set Ω :=
    {ω | k ≤ e * t.card ∧ (∃ a, ∀ i ∈ t, color i = a) ∧ ω ∈ ⋂ i ∈ t, bad i}
  have hcov : overload (Fintype.card A) e k bad s ⊆ ⋃ t ∈ s.powerset, packet t := by
    intro ω hω
    obtain ⟨t, ht, hlarge, hmono⟩ := pigeonhole color (badStarts bad s ω) (e := e) (k := k) hω
    have hmem (i) (hi : i ∈ t) : i ∈ s ∧ ω ∈ bad i := mem_filter.mp (ht hi)
    refine Set.mem_biUnion (mem_powerset.mpr (fun i hi => (hmem i hi).1))
      (show ω ∈ packet t from ⟨hlarge, hmono, Set.mem_iInter₂.mpr ?_⟩)
    exact fun i hi => (hmem i hi).2
  have hpacket (t : Finset C) : P (packet t) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ k := by
    rcases (packet t).eq_empty_or_nonempty with h | ⟨ω, hl, ⟨a, ha⟩, _⟩
    · rw [h, measure_empty]
      exact zero_le
    exact (measure_mono (fun _ h => h.2.2)).trans (all_bad_bound ind rare t a ha hl)
  apply ((measure_mono hcov).trans (measure_biUnion_finset_le s.powerset packet)).trans
  apply (sum_le_sum (fun t _ => hpacket t)).trans
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_left (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hs) _

/-- The probability of any overloaded path of length `k` is at most `2⁻ᵏ`. -/
theorem paths_bound
    (ind : ∀ a, iIndepSet (fun i : {i // color i = a} => bad i.val) P)
    (rare : ∀ i, P (bad i) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ e)
    (paths : Finset (Finset C)) (hcount : paths.card ≤ Fintype.card A ^ k)
    (hsize : ∀ s ∈ paths, s.card ≤ k) :
    P (⋃ s ∈ paths, overload (Fintype.card A) e k bad s) ≤ ((2 : ℝ≥0∞)⁻¹) ^ k := by
  apply (measure_biUnion_finset_le paths _).trans
  apply (sum_le_sum (fun s hs => overload_bound ind rare s (hsize s hs))).trans
  rw [sum_const, nsmul_eq_mul]
  have hcount' : (paths.card : ℝ≥0∞) ≤ (Fintype.card A : ℝ≥0∞) ^ k := by exact_mod_cast hcount
  apply (mul_le_mul_left hcount' _).trans
  have h0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := A) |>.ne'
  have ht : (Fintype.card A : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [← mul_pow, ← mul_pow, mul_comm 4, ENNReal.mul_inv (.inl h0) (.inl ht),
    mul_left_comm (2 : ℝ≥0∞), ENNReal.mul_inv_cancel_left h0 ht,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (.inl (by norm_num)) (.inl ENNReal.ofNat_ne_top),
    ENNReal.mul_inv_cancel_left (by norm_num) ENNReal.ofNat_ne_top]

/-- First Borel–Cantelli conclusion simultaneously over all the paths at
each sufficiently large level. No independence between paths is needed. -/
theorem ae_few_bad_starts
    (ind : ∀ a, iIndepSet (fun i : {i // color i = a} => bad i.val) P)
    (rare : ∀ i, P (bad i) ≤ ((4 * Fintype.card A : ℝ≥0∞)⁻¹) ^ e)
    (paths : ℕ → Finset (Finset C)) (hcount : ∀ k, (paths k).card ≤ Fintype.card A ^ k)
    (hsize : ∀ k, ∀ s ∈ paths k, s.card ≤ k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ s ∈ paths k,
      e * (badStarts bad s ω).card < Fintype.card A * k := by
  let E (k : ℕ) := ⋃ s ∈ paths k, overload (Fintype.card A) e k bad s
  have hb : ∀ k, P (E k) ≤ ((2 : ℝ≥0∞)⁻¹) ^ k :=
    fun k => paths_bound ind rare (paths k) (hcount k) (hsize k)
  have hs : (∑' k, P (E k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with k hk
  exact fun s hs' => lt_of_not_ge fun h => hk (Set.mem_biUnion hs' h)

end ProofAtlas.FPP

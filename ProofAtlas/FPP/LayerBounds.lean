module

public import ProofAtlas.FPP.LayerSlots

/-!
# Bounds on the faces of a finite parameter box

On the event U ≤ contactThreshold s all jumps above that threshold
vanish. On its complement the full law is at most two, which gives
a direct comparison with the two-point contact law. For the lower
estimate retain one jump and use concavity on the common edge space.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Layers
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {j : ℕ} {h H q w : ℝ≥0} {t p T : Fin j → ℝ≥0} {s : ℝ}

def excess (s : ℝ) (q : ℝ≥0) := lawTime (twoPoint q) (diamondPoint s) - 1

theorem excess_pos (hs : s ∈ Icc (0:ℝ) 1) (hq : q < contactThreshold s) :
    0 < excess s q := by
  apply sub_pos.mpr
  exact (one_le_twoPoint q hs).lt_of_ne fun e =>
    hq.not_ge ((twoPoint_contact_iff hs q).mp e.symm)

theorem base_lower (h : ℝ≥0) (t p : Fin j → ℝ≥0) (hs : s ∈ Icc (0:ℝ) 1) :
    1 + (h : ℝ) ≤ lawTime (law h t p) (diamondPoint s) := by
  have hm (r : ℝ) : (1+h)*1 ≤ value h t p r := by rw [mul_one]; exact le_self_add
  have e := lawTime_compare measurable_const (measurable_value _ _ _) (hasLaw_one _)
    (hasLaw_value h t p) (ae_of_all _ hm) (diamondPoint s)
  simpa only [lawTime_unit, diamondPoint_oneNorm hs, NNReal.coe_add, NNReal.coe_one,
    mul_one] using e

theorem jump_lower (h : ℝ≥0) (i : Fin j) (hs : s ∈ Icc (0:ℝ) 1)
    (hq : p i ≤ q) (hw : w ≤ t i) (hw' : w ≤ 1) :
    1 + excess s q * w ≤ lawTime (law h t p) (diamondPoint s) := by
  have hm (r : ℝ) : (1-w)*1 + w * twoWeight q r ≤ value h t p r := by
    rw [mul_one]
    by_cases hr : r ≤ (q:ℝ)
    · rw [twoWeight,ite_eq_left hr,mul_one,tsub_add_cancel_of_le hw']
      exact (value_mem h t p r).1
    · have hr' : (p i : ℝ) < r := lt_of_le_of_lt (NNReal.coe_le_coe.mpr hq) (lt_of_not_ge hr)
      rw [twoWeight,ite_eq_right hr,mul_two,← add_assoc,tsub_add_cancel_of_le hw']
      refine add_le_add le_self_add (hw.trans ?_)
      apply le_trans _ (Finset.single_le_sum
        (f := fun k => jump (t k) (p k) r) (fun _ _ => zero_le) (Finset.mem_univ i))
      rw [jump,ite_eq_left hr']
  have e := lawTime_weighted measurable_const (measurable_twoWeight q) (measurable_value _ _ _)
    (hasLaw_one _) (hasLaw_twoWeight q) (hasLaw_value h t p) (ae_of_all _ hm) (diamondPoint s)
  rw [lawTime_unit, diamondPoint_oneNorm hs, NNReal.coe_sub hw', NNReal.coe_one] at e
  unfold excess
  linarith

theorem time_upper (hs : s ∈ Icc (0:ℝ) 1) (hc : cap h t ≤ 2)
    (hh : h ≤ H) (ht : ∀ i, t i ≤ T i ∨ contactThreshold s ≤ p i) :
    lawTime (law h t p) (diamondPoint s) ≤ (cap H T : ℝ) := by
  let a := cap H T
  have ha : 1 ≤ a := le_self_add.trans le_self_add
  have hpos := zero_lt_one.trans_le ha
  have hm (r : ℝ) : a⁻¹ * value h t p r ≤ twoWeight (contactThreshold s) r := by
    rw [inv_mul_le_iff₀ hpos]
    by_cases hr : r ≤ (contactThreshold s : ℝ)
    · rw [twoWeight,ite_eq_left hr,mul_one]
      refine add_le_add (add_le_add le_rfl hh) (Finset.sum_le_sum fun i _ => ?_)
      rcases ht i with hi | hi
      · exact (jump_le _ _ _).trans hi
      · rw [jump,ite_eq_right (not_lt_of_ge (hr.trans (NNReal.coe_le_coe.mpr hi)))]
        exact zero_le
    · rw [twoWeight,ite_eq_right hr]
      exact ((value_mem h t p r).2.trans hc).trans (le_mul_of_one_le_left zero_le ha)
  have e := lawTime_compare (measurable_value _ _ _) (measurable_twoWeight _)
    (hasLaw_value h t p) (hasLaw_twoWeight _) (ae_of_all _ hm) (diamondPoint s)
  rwa [contactThreshold_spec hs,NNReal.coe_inv,inv_mul_le_iff₀ (NNReal.coe_pos.mpr hpos),
    mul_one] at e

theorem time_last (hs : s ∈ Icc (0:ℝ) 1) (hc : cap h t ≤ 2)
    (hp : ∀ i, contactThreshold s ≤ p i) :
    lawTime (law h t p) (diamondPoint s) = 1 + (h:ℝ) := by
  refine le_antisymm ?_ (base_lower _ _ _ hs)
  simpa [cap] using time_upper (t := t) (p := p) (T := 0) hs hc (le_refl h) (fun i => Or.inr (hp i))

def tail (T : Fin j → ℝ≥0) (i : Fin j) : ℝ≥0 := ∑ r, if i < r then T r else 0

theorem odd_upper {i : Fin j} (hs : s ∈ Icc (0:ℝ) 1) (hc : cap h t ≤ 2)
    (hh : h ≤ H) (ht : t ≤ T) (hi : t i ≤ w) (hp : ∀ r, r < i → contactThreshold s ≤ p r) :
    lawTime (law h t p) (diamondPoint s) ≤ 1 + (w:ℝ) + H + tail T i := by
  let U (r : Fin j) := (if r = i then w else 0) + (if i < r then T r else 0)
  have hu (r : Fin j) : t r ≤ U r ∨ contactThreshold s ≤ p r := by
    rcases lt_trichotomy r i with h | h | h
    · exact Or.inr (hp r h)
    · subst r
      exact Or.inl (by simpa [U] using hi)
    · exact Or.inl (by simpa [U,h,h.ne'] using ht r)
  have he : cap H U = 1 + H + (w + tail T i) := by
    simp only [cap,U, Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,ite_true,tail]
  refine (time_upper hs hc hh hu).trans_eq ?_
  rw [he]
  push_cast
  ring

theorem even_upper {i : Fin j} (hs : s ∈ Icc (0:ℝ) 1) (hc : cap h t ≤ 2)
    (hh : h ≤ H) (ht : t ≤ T) (hp : ∀ r, r ≤ i → contactThreshold s ≤ p r) :
    lawTime (law h t p) (diamondPoint s) ≤ 1 + (H:ℝ) + tail T i := by
  let U (r : Fin j) := if i < r then T r else 0
  have hu (r : Fin j) : t r ≤ U r ∨ contactThreshold s ≤ p r := by
    rcases le_or_gt r i with h | h
    · exact Or.inr (hp r h)
    · exact Or.inl (by simpa [U,h] using ht r)
  exact (time_upper hs hc hh hu).trans_eq (by rw [cap, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one]; rfl)

end ProofAtlas.FPP.Lattice.Layers

module

public import ProofAtlas.FPP.CoupledLimit

/-!
# Transfer of contact with the unit diamond

For bounded laws on [1,M] the contact set depends only on the atom at
one. The approximation from above uses smaller and smaller gaps above
one. It allows arbitrary nonatomic mass accumulating at the minimum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ≥0} {ν ρ : AdmissibleLaw} {s : ℝ} {M : ℝ≥0}

private theorem contact_transfer (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : lawTime ν (diamondPoint s) = 1) (hy : ∀ᵐ ω ∂P, 1 ≤ Y ω)
    {d : ℝ≥0} (hd : 0 < d) (hd' : d ≤ 1)
    (h : ∀ᵐ ω ∂P, (1-d) + d*Y ω ≤ X ω) : lawTime ρ (diamondPoint s) = 1 := by
  have hp := lawTime_weighted (a := 1-d) (b := d) measurable_const hY hX
    (hasLaw_one P) hlY hlX (by simpa using h) (diamondPoint s)
  rw [lawTime_unit, diamondPoint_oneNorm hs, hx, NNReal.coe_sub hd', NNReal.coe_one] at hp
  refine le_antisymm ?_ (one_le_lawTime hY hlY hy hs)
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hd)
  linarith

private def cut (X : Ω → ℝ≥0) (d : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if X ω ≤ 1+d then 1 else 2

private theorem cut_measurable (hX : Measurable X) (d : ℝ≥0) : Measurable (cut X d) :=
  Measurable.ite (measurableSet_le hX measurable_const) measurable_const measurable_const

omit [MeasurableSpace Ω] in
private theorem cut_bounds (X : Ω → ℝ≥0) (d : ℝ≥0) (ω : Ω) : cut X d ω ∈ Icc 1 2 := by
  unfold cut; split <;> norm_num

private theorem contact_cut (hX : Measurable X) (hlX : HasLaw X ν.val P)
    (hs : s ∈ Icc (0 : ℝ) 1) (h₁ : ∀ᵐ ω ∂P, 1 ≤ X ω)
    (hx : lawTime ν (diamondPoint s) = 1) (d : ℝ≥0) (hd : 0 < d) (hd' : d ≤ 1) :
    lawTime (boundedLaw (cut_measurable hX d) (ae_of_all P (cut_bounds X d))) (diamondPoint s) = 1 := by
  refine contact_transfer hX (cut_measurable hX d) hlX (hasLaw_bounded _ _) hs hx
    (ae_of_all _ fun ω => (cut_bounds X d ω).1) hd hd' ?_
  filter_upwards [h₁] with ω hω
  unfold cut
  split
  · rw [mul_one, tsub_add_cancel_of_le hd']
    exact hω
  · rename_i h
    rw [mul_two, ← add_assoc, tsub_add_cancel_of_le hd']
    exact (lt_of_not_ge h).le

private theorem hasLaw_cut_zero (hX : Measurable X) (hlX : HasLaw X ν.val P)
    (h₁ : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    HasLaw (cut X 0) (twoPoint (ν.val {1})).val P := by
  have hA : P {ω | X ω ≤ 1 + 0} = ↑(ν.val {1}) := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← hlX.map_eq,
      Measure.map_apply hX (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [h₁] with ω hω
    simp [le_antisymm_iff, hω]
  exact hasLaw_twoPoint_event (A := {ω | X ω ≤ 1 + 0}) (ProbabilityMeasure.apply_le_one _ _)
    (measurableSet_le hX measurable_const) hA

theorem twoPoint_contact_of_contact (hX : Measurable X) (hlX : HasLaw X ν.val P)
    (hs : s ∈ Icc (0 : ℝ) 1) (h₁ : ∀ᵐ ω ∂P, 1 ≤ X ω)
    (hx : lawTime ν (diamondPoint s) = 1) :
    lawTime (twoPoint (ν.val {1})) (diamondPoint s) = 1 := by
  let d (n : ℕ) : ℝ≥0 := 1/(n+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd' (n : ℕ) : d n ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ≥0)+1)).mpr
    (le_add_of_nonneg_left zero_le)
  have ht : Tendsto d atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => cut X (d n) ω) atTop (𝓝 (cut X 0 ω)) := by
    refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
    rcases le_or_gt (X ω) 1 with h | h
    · exact Eventually.of_forall fun n => by simp [cut, h, h.trans (le_add_of_nonneg_right zero_le)]
    · have hs' : Tendsto (fun n => 1+d n) atTop (𝓝 1) := by simpa using ht.const_add 1
      filter_upwards [hs'.eventually (gt_mem_nhds h)] with n hn
      simp [cut, h.not_ge, (show 1+d n < X ω from hn).not_ge]
  let laws := fun n => boundedLaw (cut_measurable hX (d n)) (ae_of_all P (cut_bounds X (d n)))
  have htime := lawTime_tendsto_coupled (laws := laws) (M := 2) (by norm_num)
    (hasLaw_cut_zero hX hlX h₁) (ae_of_all _ fun ω => (cut_bounds _ _ ω).2)
    (fun n => hasLaw_bounded _ _) (fun n => ae_of_all _ fun ω => (cut_bounds _ _ ω).2)
    hlim (diamondPoint s)
  exact tendsto_nhds_unique htime (tendsto_const_nhds.congr fun n =>
    (contact_cut hX hlX hs h₁ hx (d n) (hd n) (hd' n)).symm)

/-- The minimum atom alone determines all contacts of a bounded law. -/
theorem contact_iff_twoPoint (hX : Measurable X) (hlX : HasLaw X ν.val P)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ᵐ ω ∂P, X ω ∈ Icc 1 M) :
    lawTime ν (diamondPoint s) = 1 ↔
      lawTime (twoPoint (ν.val {1})) (diamondPoint s) = 1 := by
  have h₁ := h.mono fun _ hω => hω.1
  refine ⟨twoPoint_contact_of_contact hX hlX hs h₁, fun hx => ?_⟩
  let d : ℝ≥0 := 1/(M+1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < M+1)).mpr (le_add_of_nonneg_left zero_le)
  apply contact_transfer (cut_measurable hX 0) hX (hasLaw_cut_zero hX hlX h₁) hlX hs hx h₁ hd hd'
  filter_upwards [h] with ω hω
  unfold cut
  split
  · rename_i hle
    rw [(hω.1.antisymm (by simpa using hle)).symm, mul_one, tsub_add_cancel_of_le hd']
  · have hh : d * X ω ≤ 1 := by
      rw [show d = 1/(M+1) from rfl, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact hω.2.trans (le_add_of_nonneg_right zero_le)
    exact (add_le_add (tsub_le_self : 1-d ≤ 1) hh).trans_eq (by norm_num)

end ProofAtlas.FPP.Lattice

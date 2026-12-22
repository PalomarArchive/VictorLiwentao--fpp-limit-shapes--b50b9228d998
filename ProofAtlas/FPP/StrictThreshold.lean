module

public import ProofAtlas.FPP.RightConvergence

/-! # From persistence of slower speeds to separation of directional thresholds -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

theorem contactThreshold_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 < contactThreshold s := by
  by_contra! h
  have hc := (twoPoint_contact_iff hs 0).mpr h
  have hh : ∀ᵐ t ∂Rounding.uniform, 2 * (1 : ℝ≥0) ≤ twoWeight 0 t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    simp [twoWeight, ht.1.not_ge]
  have hh' := lawTime_compare measurable_const (measurable_twoWeight 0)
    (hasLaw_one Rounding.uniform) (hasLaw_twoWeight 0) hh (diamondPoint s)
  rw [lawTime_unit, diamondPoint_oneNorm hs, hc] at hh'
  norm_num at hh'

theorem last_contact {p : ℝ≥0} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint s) = 1) :
    ∃ b ∈ Icc s 1, lawTime (twoPoint p) (diamondPoint b) = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, b < t → 1 < lawTime (twoPoint p) (diamondPoint t) := by
  let S := Icc s 1 ∩ {t | lawTime (twoPoint p) (diamondPoint t) = 1}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq ((lawTime_continuous _).comp continuous_diamondPoint) continuous_const)
  have ha := hS.sSup_mem (show S.Nonempty from ⟨s,⟨le_rfl,hs.2⟩,hc⟩)
  refine ⟨sSup S,ha.1,ha.2,fun t ht h => lt_of_le_of_ne (one_le_twoPoint p ht) ?_⟩
  exact fun he => h.not_ge (le_csSup hS.bddAbove ⟨⟨ha.1.1.trans h.le,ht.2⟩,he.symm⟩)

theorem Oriented.exists_rightLimit {p : ℝ≥0} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint s) = 1) :
    ∃ b ∈ Icc s 1, Oriented.RightLimit p b := by
  obtain ⟨b,hb,hc',hmax⟩ := last_contact hs hc
  exact ⟨b,hb,Oriented.rightLimit_of_contact ⟨hs.1.trans hb.1,hb.2⟩ hc' hmax⟩

def Oriented.ContactBelow : Prop :=
  ∀ {p : ℝ≥0} {a b : ℝ}, 0 < p → 0 ≤ a → a < b → b ≤ 1 → Oriented.RightLimit p b →
    ∃ r : ℝ≥0, r < p ∧ lawTime (twoPoint r) (diamondPoint a) = 1

theorem contactThreshold_strict_of_below (h : Oriented.ContactBelow) :
    StrictMonoOn contactThreshold (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  obtain ⟨b,hb,hl⟩ := Oriented.exists_rightLimit ht (contactThreshold_spec ht)
  obtain ⟨r,hr,hc⟩ := h (contactThreshold_pos ht) hs.1 (hst.trans_le hb.1) hb.2 hl
  exact ((twoPoint_contact_iff hs r).mp hc).trans_lt hr

end ProofAtlas.FPP.Lattice

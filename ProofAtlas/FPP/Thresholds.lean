module

public import ProofAtlas.FPP.Contact

/-! # Closed contact intervals in direction and probability -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

@[fun_prop] theorem continuous_diamondPoint : Continuous diamondPoint := by
  unfold diamondPoint
  fun_prop

theorem lawTime_diamond_mono (ν : AdmissibleLaw) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lawTime ν (diamondPoint a) ≤ lawTime ν (diamondPoint b) := by
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · rw [show a = b by linarith]
  have he : ((b+a)/(2*b)) • diamondPoint b + ((b-a)/(2*b)) • diamondPoint (-b) =
      diamondPoint a := by
    ext <;> simp [diamondPoint] <;> field_simp <;> ring
  have hs : lawTime ν (diamondPoint (-b)) = lawTime ν (diamondPoint b) := by
    have hx : diamondPoint (-b) = ((diamondPoint b).2,(diamondPoint b).1) := by
      ext <;> simp [diamondPoint]; ring
    rw [hx, lawTime, planeTime_swap, lawTime]
  rw [← he]
  refine (lawTime_add_le _ _ _).trans ?_
  rw [lawTime_smul, lawTime_smul, hs, abs_of_nonneg (by positivity : 0 ≤ (b+a)/(2*b)),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)), ← add_mul, ← add_div,
    show b + a + (b-a) = 2*b by ring, div_self (by positivity), one_mul]

theorem twoPoint_one {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    lawTime (twoPoint 1) (diamondPoint s) = 1 := by
  refine le_antisymm ?_ (one_le_twoPoint _ hs)
  have h : twoWeight 1 ≤ᵐ[Rounding.uniform] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    simp [twoWeight,ht.2]
  have he := lawTime_mono (measurable_twoWeight 1) measurable_const
    (hasLaw_twoWeight 1) (hasLaw_one _) h (diamondPoint s)
  rwa [lawTime_unit, diamondPoint_oneNorm hs] at he

def contactThreshold (s : ℝ) : ℝ≥0 :=
  sInf {p : ℝ≥0 | lawTime (twoPoint p) (diamondPoint s) = 1}

theorem contactThreshold_le_one {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : contactThreshold s ≤ 1 :=
  csInf_le (OrderBot.bddBelow _) (twoPoint_one hs)

theorem contactThreshold_spec {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    lawTime (twoPoint (contactThreshold s)) (diamondPoint s) = 1 :=
  (isClosed_eq (twoPoint_continuous _) continuous_const).csInf_mem
    ⟨1,twoPoint_one hs⟩ (OrderBot.bddBelow _)

theorem twoPoint_contact_iff {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (p : ℝ≥0) :
    lawTime (twoPoint p) (diamondPoint s) = 1 ↔ contactThreshold s ≤ p := by
  refine ⟨fun hp => csInf_le (OrderBot.bddBelow _) hp, fun hp => ?_⟩
  exact ((twoPoint_antitone _ hp).trans_eq (contactThreshold_spec hs)).antisymm
    (one_le_twoPoint _ hs)

theorem contactThreshold_mono : MonotoneOn contactThreshold (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  rw [← twoPoint_contact_iff hs]
  exact ((lawTime_diamond_mono _ hs.1 hst).trans_eq (contactThreshold_spec ht)).antisymm
    (one_le_twoPoint _ hs)

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.InfiniteInterpolation

/-! # Prescribing the signs of successive radial differences -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

def radialFactor (ν : AdmissibleLaw) (s : ℝ) : ℝ := (lawTime ν (diamondPoint s))⁻¹

theorem radialFactor_max (ν : AdmissibleLaw) (s : ℝ) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ a • diamondPoint s ∈ limitShape ν} (radialFactor ν s) := by
  have hp : 0 < lawTime ν (diamondPoint s) := lawTime_pos ν (by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [diamondPoint,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
    linarith)
  refine ⟨⟨(inv_pos.mpr hp).le,?_⟩,?_⟩
  · change lawTime ν _ ≤ 1
    rw [lawTime_smul,radialFactor,abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rintro a ⟨ha,hh⟩
    change lawTime ν _ ≤ 1 at hh
    rwa [lawTime_smul,abs_of_nonneg ha,← le_div_iff₀ hp,one_div] at hh

def Window (ν : AdmissibleLaw) (ε : ℝ) : Prop :=
  ∀ᵐ (x : ℝ≥0) ∂ν.val.toMeasure, (x:ℝ) ∈ Icc 1 (1+ε)

/-- The contact set on the entire line, including its reflected half. -/
theorem contact_line {ν : AdmissibleLaw} {ε r : ℝ} (hw : Window ν ε)
    (hr : r ≤ 1) (hc : ∀ s ∈ Icc (0:ℝ) 1, lawTime ν (diamondPoint s) = 1 ↔ s ≤ r)
    (s : ℝ) : lawTime ν (diamondPoint s) = 1 ↔ |s| ≤ r := by
  have he : lawTime ν (diamondPoint s) = lawTime ν (diamondPoint |s|) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    have hx : diamondPoint (-s) = ((diamondPoint s).2,(diamondPoint s).1) := by
      ext <;> simp [diamondPoint]; ring
    rw [abs_of_nonpos hs,hx,lawTime,lawTime,planeTime_swap]
  rw [he]
  rcases le_or_gt |s| 1 with hs | hs
  · exact hc _ ⟨abs_nonneg _,hs⟩
  have hl := lawTime_mono measurable_const measurable_id
    (hasLaw_one ν.val.toMeasure) (show ProbabilityTheory.HasLaw id ν.val.toMeasure ν.val.toMeasure
      from ⟨measurable_id.aemeasurable,Measure.map_id⟩)
    (hw.mono fun x hx ↦ show (1:ℝ≥0) ≤ x by exact_mod_cast hx.1) (diamondPoint |s|)
  rw [lawTime_unit,oneNorm] at hl
  have h₁ := abs_sub (diamondPoint |s|).1 (diamondPoint |s|).2
  rw [show (diamondPoint |s|).1 - (diamondPoint |s|).2 = |s| by simp [diamondPoint]; ring,
    abs_abs] at h₁
  exact iff_of_false (hs.trans_le (h₁.trans hl)).ne' (hr.trans_lt hs).not_ge

def Signed (σ : Ordering) (a b : ℝ) : Prop :=
  match σ with
  | .lt => a < b
  | .eq => a = b
  | .gt => b < a

theorem prescribed_signs {s : ℕ → ℝ} {ε r : ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) (σ : ℕ → Ordering) :
    ∃ μ ν : AdmissibleLaw, Window μ ε ∧ Window ν ε ∧
      (∀ t, lawTime μ (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      (∀ t, lawTime ν (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      ∀ n, Signed (σ n) (radialFactor μ (s n)) (radialFactor ν (s n)) := by
  obtain ⟨lo,hi,h,ρ,_,hw,he,hc,_⟩ := infinite_interpolation hstart ha ht hr hε
  let l (i : ℕ) : Icc (lo i) (hi i) := ⟨lo i,le_rfl,(h i).2.1.le⟩
  let u (i : ℕ) : Icc (lo i) (hi i) := ⟨hi i,(h i).2.1.le,le_rfl⟩
  let x (i : ℕ) := if σ i = .lt then u i else l i
  let y (i : ℕ) := if σ i = .gt then u i else l i
  have hr' := (ha.antitone.le_of_tendsto ht 0).trans hstart
  refine ⟨ρ x,ρ y,hw x,hw y,contact_line (hw x) hr' (hc x),contact_line (hw y) hr' (hc y),
    fun n ↦ ?_⟩
  have hlo : 0 < lo n := zero_lt_one.trans (h n).1
  have hh : (hi n)⁻¹ < (lo n)⁻¹ :=
    (inv_lt_inv₀ (hlo.trans (h n).2.1) hlo).mpr (h n).2.1
  rw [radialFactor,radialFactor,he,he]
  cases hσ : σ n <;> simp [Signed,x,y,l,u,hσ,hh]

theorem infinite_reversals {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ν : AdmissibleLaw, Window μ ε ∧ Window ν ε ∧
      (∀ t, lawTime μ (diamondPoint t) = 1 ↔ t = 0) ∧
      (∀ t, lawTime ν (diamondPoint t) = 1 ↔ t = 0) ∧
      ∀ n : ℕ, radialFactor μ (1/((2*n:ℕ)+1:ℝ)) < radialFactor ν (1/((2*n:ℕ)+1:ℝ)) ∧
        radialFactor ν (1/((2*n+1:ℕ)+1:ℝ)) < radialFactor μ (1/((2*n+1:ℕ)+1:ℝ)) := by
  let s := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have ha : StrictAnti s := fun i j hij ↦ one_div_lt_one_div_of_lt (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hij 1)
  obtain ⟨μ,ν,hμ,hν,hc,hc',h⟩ := prescribed_signs (show s 0 ≤ 1 by simp [s]) ha
    tendsto_one_div_add_atTop_nhds_zero_nat le_rfl hε (fun n ↦ if Even n then .lt else .gt)
  refine ⟨μ,ν,hμ,hν,by simpa using hc,by simpa using hc',fun n ↦ ?_⟩
  exact ⟨by simpa [Signed,s,Nat.even_iff] using h (2*n),
    by simpa [Signed,s,Nat.even_iff] using h (2*n+1)⟩

end ProofAtlas.FPP.Interpolation

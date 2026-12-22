module

public import ProofAtlas.FPP.SharpDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Radial multipliers on the diamond
The positive reciprocal map is differentiable in both directions.
This transfers the sharp dimension and interpolation assertions from
gauge samples to the radii themselves.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open Set MeasureTheory
open scoped NNReal ENNReal

theorem diamondPoint_ne_zero (s : ℝ) : diamondPoint s ≠ 0 := by
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [diamondPoint,Prod.fst_zero,Prod.snd_zero] at hx hy
  linarith

theorem gauge_diamond_pos (ν : AdmissibleLaw) (s : ℝ) :
    0 < gauge (limitShape ν) (diamondPoint s) := by
  rw [gauge_limitShape]
  exact lawTime_pos ν (diamondPoint_ne_zero s)

def rayRadius (ν : AdmissibleLaw) (s : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r • diamondPoint s ∈ limitShape ν}

theorem rayRadius_isGreatest (ν : AdmissibleLaw) (s : ℝ) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ r • diamondPoint s ∈ limitShape ν}
      (gauge (limitShape ν) (diamondPoint s))⁻¹ := by
  rw [gauge_limitShape]
  have hp := lawTime_pos ν (diamondPoint_ne_zero s)
  have h (r : ℝ) (hr : 0 ≤ r) : r • diamondPoint s ∈ limitShape ν ↔
      r ≤ (lawTime ν (diamondPoint s))⁻¹ := by
    rw [limitShape,mem_ofPred_eq,lawTime_smul,abs_of_nonneg hr,← one_div,le_div_iff₀ hp]
  exact ⟨⟨(inv_pos.mpr hp).le,(h _ (inv_pos.mpr hp).le).mpr le_rfl⟩,
    fun r hr => (h r hr.1).mp hr.2⟩

theorem rayRadius_eq (ν : AdmissibleLaw) (s : ℝ) :
    rayRadius ν s = (gauge (limitShape ν) (diamondPoint s))⁻¹ :=
  (rayRadius_isGreatest ν s).csSup_eq

theorem rayRadius_pos (ν : AdmissibleLaw) (s : ℝ) : 0 < rayRadius ν s :=
  (inv_pos.mpr (gauge_diamond_pos ν s)).trans_eq (rayRadius_eq ν s).symm

variable {d k : ℕ} {S : Fin d → ℝ}

def radiiData (k : ℕ) (S : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧ z = fun i => rayRadius ν (S i)}

theorem radiiData_eq (k : ℕ) (S : Fin d → ℝ) :
    radiiData k S = (fun x : Fin d → ℝ => x⁻¹) '' radialData k S := by
  ext x
  constructor
  · rintro ⟨ν,hν,rfl⟩
    exact ⟨_,⟨ν,hν,rfl⟩,funext fun i => (rayRadius_eq ν (S i)).symm⟩
  rintro ⟨_,⟨ν,hν,rfl⟩,rfl⟩
  exact ⟨ν,hν,funext fun i => (rayRadius_eq ν (S i)).symm⟩

private theorem dimH_inv_le {U : Set (Fin d → ℝ)} (h : ∀ x ∈ U, ∀ i, x i ≠ 0) :
    dimH ((fun x : Fin d → ℝ => x⁻¹) '' U) ≤ dimH U := by
  have hd : DifferentiableOn ℝ (fun x : Fin d → ℝ => x⁻¹) U := by
    apply differentiableOn_pi.mpr
    intro i
    exact (differentiable_apply i).differentiableOn.inv fun x hx => h x hx i
  exact hd.dimH_image_le

theorem dimH_radiiData_eq (k : ℕ) (S : Fin d → ℝ) :
    dimH (radiiData k S) = dimH (radialData k S) := by
  apply le_antisymm
  · rw [radiiData_eq]
    apply dimH_inv_le
    rintro _ ⟨ν,_,rfl⟩ i
    exact (gauge_diamond_pos ν _).ne'
  have h : ∀ x ∈ radiiData k S, ∀ i, x i ≠ 0 := by
    rintro _ ⟨ν,_,rfl⟩ i
    exact (rayRadius_pos ν _).ne'
  have hr := dimH_inv_le h
  rw [radiiData_eq,image_image] at hr
  simpa only [inv_inv,image_id',radiiData_eq] using hr

theorem dimH_radiiData (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) :
    dimH (radiiData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  (dimH_radiiData_eq _ _).trans (dimH_radialData hk hs hi)

end ProofAtlas.FPP.Lattice

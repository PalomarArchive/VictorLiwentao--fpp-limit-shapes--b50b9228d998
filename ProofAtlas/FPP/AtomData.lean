module

public import ProofAtlas.FPP.Atoms

/-!
# The observation sets of Theorem 1.2
The gauge is the homogeneous extension of the reciprocal radial data.
A probability simplex chart omits the first mass.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set
open scoped NNReal ENNReal

/-- A point on the unit diamond in the sector between the diagonal and the horizontal. -/
def diamondPoint (s : ℝ) : Plane := ((1+s)/2,(1-s)/2)

theorem diamondPoint_norm {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖diamondPoint s‖ ≤ 1 := by
  simp only [diamondPoint, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  constructor <;> constructor <;> linarith [hs.1, hs.2]

theorem gauge_limitShape (ν : AdmissibleLaw) (y : Plane) :
    gauge (limitShape ν) y = lawTime ν y := by
  by_cases hy : y = 0
  · simp [hy, lawTime_zero]
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let x : Direction := ⟨‖y‖⁻¹ • y, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  have hk := limitShape_compact ν
  have hc := limitShape_convex ν
  have ho := zero_interior_limitShape ν
  have hx := (limitShape_iff_radial hk hc ho ν).mp rfl x
  rw [radial, reciprocal_radius hk hc ho] at hx
  change gauge (limitShape ν) (‖y‖⁻¹ • y) = lawTime ν (‖y‖⁻¹ • y) at hx
  rw [gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, lawTime_smul,
    abs_of_pos (inv_pos.mpr hp)] at hx
  exact mul_left_cancel₀ (inv_ne_zero hp.ne') hx

variable {d k : ℕ}

/-- Gauge samples at arbitrary points of the plane, including repeated points. -/
def observations (k : ℕ) (X : Fin d → Plane) : Set (Fin d → ℝ) :=
  {z | ∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧
    z = fun i => gauge (limitShape ν) (X i)}

/-- The set ℛₖ(S) in the paper. -/
def radialData (k : ℕ) (S : Fin d → ℝ) : Set (Fin d → ℝ) :=
  observations k (diamondPoint ∘ S)

namespace Atoms

variable {j : ℕ}

abbrev Coordinates (j : ℕ) := (Fin (j+1) → ℝ) × (Fin j → ℝ)

def addProb (x : Coordinates j) : LabelData (j+1) :=
  (x.1, Fin.cons (1 - ∑ i, x.2 i) x.2)

def dropProb (u : LabelData (j+1)) : Coordinates j := (u.1, fun i => u.2 i.succ)

theorem addProb_dropProb {u : LabelData (j+1)} {ν : AdmissibleLaw} (h : Labelled ν u) :
    addProb (dropProb u) = u := by
  refine Prod.ext rfl ?_
  have hs := h.2.2.1
  rw [Fin.sum_univ_succ] at hs
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [addProb, dropProb, Fin.cons_zero]
    linarith
  · simp only [addProb, dropProb, Fin.cons_succ]

theorem dist_addProb_le (x y : Coordinates j) :
    dist (addProb x) (addProb y) ≤ (j+1 : ℝ) * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hD : dist x y ≤ (j+1 : ℝ) * dist x y := le_mul_of_one_le_left hd (by simp)
  have h (i) : dist (x.2 i) (y.2 i) ≤ dist x y :=
    (dist_le_pi_dist _ _ i).trans (by rw [Prod.dist_eq]; exact le_max_right ..)
  rw [Prod.dist_eq]
  refine max_le (le_trans (b := dist x y) ?_ hD) ?_
  · exact show dist x.1 y.1 ≤ dist x y from by rw [Prod.dist_eq]; exact le_max_left ..
  apply (dist_pi_le_iff (hd.trans hD)).mpr
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [addProb, Fin.cons_zero, Real.dist_eq, sub_sub_sub_cancel_left,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin j, dist x y := Finset.sum_le_sum fun i _ => by
        simpa [Real.dist_eq, abs_sub_comm] using h i
      _ = j * dist x y := by simp
      _ ≤ _ := by linarith
  · simpa only [addProb, Fin.cons_succ] using (h i).trans hD

def graph (n : ℕ) (X : Fin d → Plane) (x : Coordinates j) (z : Fin d → ℝ) : Prop :=
  ∃ ν : AdmissibleLaw, Patch n ν (addProb x) ∧ z = fun i => lawTime ν (X i)

theorem observations_eq (k : ℕ) (X : Fin d → Plane) :
    observations k X =
      ⋃ j : Fin k, ⋃ n : ℕ, {z | ∃ x : Coordinates j.val, graph n X x z} := by
  ext z
  simp only [observations, mem_ofPred_eq, mem_iUnion, graph, gauge_limitShape]
  constructor
  · rintro ⟨ν,hM,rfl⟩
    obtain ⟨j,hj,n,u,hu⟩ := few_iff.mp hM
    exact ⟨⟨j,hj⟩,n,dropProb u,ν,by rw [addProb_dropProb hu.1]; exact hu,rfl⟩
  rintro ⟨j,n,x,ν,h,rfl⟩
  exact ⟨ν,few_of_labels j.isLt h.1,rfl⟩

end Atoms
end ProofAtlas.FPP.Lattice

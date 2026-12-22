module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import ProofAtlas.FPP.AtomData
public import ProofAtlas.FPP.LabelLip

/-!
# Upper Hausdorff dimension of finite radial data (§6.1)
On each chart the observation vector is Lipschitz as a function of the
locations and the independent probabilities. The union covers all laws
with at most k atoms, including laws with an atom at zero.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

variable {d k : ℕ}

namespace Atoms

private theorem dimH_relation {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Zero Y]
    {r : X → Y → Prop} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y a b, r x a → r y b → dist a b ≤ C * dist x y) :
    dimH {a | ∃ x, r x a} ≤ dimH (univ : Set X) := by
  classical
  let D := {x | ∃ a, r x a}
  let f : X → Y := fun x => if hx : ∃ a, r x a then hx.choose else 0
  have hf (x) (hx : x ∈ D) : r x (f x) := by
    rw [show f x = _ from dite_eq_left (show ∃ a, r x a from hx)]
    exact Exists.choose_spec hx
  have hl : LipschitzOnWith ⟨C,hC⟩ f D :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => h x y _ _ (hf x hx) (hf y hy)
  refine (dimH_mono ?_).trans (hl.dimH_image_le.trans (dimH_mono (subset_univ _)))
  rintro a ⟨x,hx⟩
  have hD : x ∈ D := ⟨_,hx⟩
  refine ⟨x,hD,dist_le_zero.mp ?_⟩
  simpa only [dist_self, mul_zero] using h x x (f x) a (hf x hD) hx

theorem dimH_graph_le (j n : ℕ) (X : Fin d → Plane) :
    dimH {z | ∃ x : Coordinates j, graph n X x z} ≤ ((j+1+j:ℕ):ℝ≥0∞) := by
  by_cases hpc : 0 < bondThreshold
  · obtain ⟨C,hC,hl⟩ := labelled_lipschitz (M := n+1) (b := 1/(n+1))
      (by positivity) (by positivity) (sprinkleRate_pos n)
      (tsub_lt_self hpc (sprinkleRate_pos n))
    refine (dimH_relation (C := C * (j+1) * ‖X‖) (by positivity) ?_).trans_eq ?_
    · rintro x y _ _ ⟨ν,hu,rfl⟩ ⟨μ,hv,rfl⟩
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      rw [Real.dist_eq]
      refine (hl ν μ _ _ hu hv (X i)).trans ?_
      calc
        _ ≤ C * ((j+1) * dist x y) * ‖X‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (dist_addProb_le x y) hC.le)
            (norm_le_pi_norm X i) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [Real.dimH_univ_eq_finrank]
      simp [Coordinates, Module.finrank_prod]
  · have he : {z | ∃ x : Coordinates j, graph n X x z} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨_,ν,_⟩
      exact hpc (zero_le.trans_lt ν.property.2)
    rw [he, dimH_empty]
    exact zero_le

end Atoms

/-- The upper bound holds for arbitrary sampling points. -/
theorem dimH_observations_le (k : ℕ) (X : Fin d → Plane) :
    dimH (observations k X) ≤ min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) := by
  refine le_min ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin d)) ?_
  rw [Atoms.observations_eq, dimH_iUnion]
  refine iSup_le fun j => ?_
  rw [dimH_iUnion]
  refine iSup_le fun n => (Atoms.dimH_graph_le j.val n X).trans ?_
  exact Nat.cast_le.mpr (by omega)

/-- Theorem 1.2, upper bound. No restrictions on the sampled directions are needed. -/
theorem dimH_radialData_le (k : ℕ) (S : Fin d → ℝ) :
    dimH (radialData k S) ≤ min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_observations_le k _

theorem dimH_observations_zero_lt (hk : 2*k-1 < d) (X : Fin d → Plane) :
    dimH (observations k X ∪ {0}) < d := by
  rw [dimH_union, dimH_singleton]
  exact max_lt ((dimH_observations_le k X).trans_lt
    ((min_le_right _ _).trans_lt (Nat.cast_lt.mpr hk))) (by exact_mod_cast Nat.zero_lt_of_lt hk)

/-- The zero profile from degenerate laws can also be excluded. -/
theorem dense_compl_observations_zero (hk : 2*k-1 < d) (X : Fin d → Plane) :
    Dense (observations k X ∪ {0})ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [Module.finrank_fin_fun]
  exact dimH_observations_zero_lt hk X

theorem volume_radialData_eq_zero (hk : 2*k-1 < d) (S : Fin d → ℝ) :
    volume (radialData k S) = 0 := by
  rw [← hausdorffMeasure_pi_real, Fintype.card_fin]
  apply hausdorffMeasure_of_dimH_lt (d := (d:ℝ≥0))
  rw [ENNReal.coe_natCast]
  exact (dimH_radialData_le k S).trans_lt ((min_le_right _ _).trans_lt (Nat.cast_lt.mpr hk))

end ProofAtlas.FPP.Lattice

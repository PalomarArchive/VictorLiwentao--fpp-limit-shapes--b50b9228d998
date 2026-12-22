module

public import ProofAtlas.FPP.Exterior

/-! # A finite-step percolation probability inequality
Opening a second, sufficiently sparse layer activates every exit
with probability at least half the new bond probability. The resulting
events can be chosen disjoint, avoiding a derivative of the law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Explore

variable {n : ℕ} {K J : Finset Vertex} {p q : Vertex × Vertex}
  {ν ρ : ProbabilityMeasure ℝ≥0}

def newExit (n : ℕ) (K : Finset Vertex) (p : Vertex × Vertex) : Set (Environment × Environment) :=
  ready n K p ×ˢ activated ((exits K).image boundaryBond) (boundaryBond p)

def gain (n : ℕ) (K : Finset Vertex) : Set (Environment × Environment) :=
  ⋃ p ∈ exits K, newExit n K p

theorem newExit_measurable (n : ℕ) (K : Finset Vertex) (p : Vertex × Vertex) :
    MeasurableSet (newExit n K p) :=
  (ready_measurable ..).prod (activated_measurable ..)

theorem gain_measurable (n : ℕ) (K : Finset Vertex) : MeasurableSet (gain n K) :=
  (exits K).finite_toSet.measurableSet_biUnion (fun p _ ↦ newExit_measurable n K p)

theorem newExit_disjoint (n : ℕ) (K : Finset Vertex) :
    (↑(exits K) : Set (Vertex × Vertex)).PairwiseDisjoint (newExit n K) := by
  intro p hp q hq hpq
  have hne : boundaryBond p ≠ boundaryBond q := mt (boundary_inj hp hq) hpq
  exact Set.disjoint_left.mpr fun _ h h' ↦ Set.disjoint_left.mp
    (activated_disjoint (Finset.mem_image_of_mem _ hq) hne) h.2 h'.2

theorem gain_lower (ν ρ : ProbabilityMeasure ℝ≥0) (n : ℕ) (K : Finset Vertex)
    (hK : ((exits K).card : ℝ) * ρ {0} ≤ 1/2) :
    (field ν).real (sealed n K) * flux ν K * ((ρ {0} : ℝ)/2) ≤
      ((field ν).prod (field ρ)).real (gain n K) := by
  rw [gain, measureReal_biUnion_finset (newExit_disjoint n K) (fun _ _ ↦ newExit_measurable ..),
    flux, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [newExit, measureReal_prod_prod, ← ready_probability]
  refine mul_le_mul_of_nonneg_left (activated_lower ρ _ ?_) measureReal_nonneg
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
    (NNReal.coe_nonneg _)) hK

theorem gain_sealed (n : ℕ) (K : Finset Vertex) : gain n K ⊆ Prod.fst ⁻¹' sealed n K := by
  intro a ha
  obtain ⟨_,_,h⟩ := mem_iUnion₂.mp ha
  exact h.1.1

theorem gain_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (gain n)) := by
  intro K J h
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (sealed_disjoint n h)
    (gain_sealed n K h₁) (gain_sealed n J h₂)

theorem gain_escape (n : ℕ) (K : Finset Vertex) : gain n K ⊆ joinFields ⁻¹' escape n := by
  intro a ha
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp ha
  exact ready_opens hp h.1 h.2.1

def complexity (n : ℕ) := (regions n).sup fun K ↦ (exits K).card

def LargeFlux (ν : ProbabilityMeasure ℝ≥0) : Prop :=
  ∀ K : Finset Vertex, (0 : Vertex) ∈ K → 1 ≤ flux ν K

theorem total_gain (n : ℕ) (hf : LargeFlux ν) (hs : (complexity n : ℝ) * ρ {0} ≤ 1/2) :
    (1 - (field ν).real (escape n)) * ((ρ {0} : ℝ)/2) ≤
      ((field ν).prod (field ρ)).real (⋃ K ∈ regions n, gain n K) := by
  rw [measureReal_biUnion_finset ((gain_disjoint n).set_pairwise _) (fun K _ ↦ gain_measurable n K),
    ← sum_sealed, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro K hK
  have hb : (exits K).card ≤ complexity n := Finset.le_sup (f := fun K ↦ (exits K).card) hK
  have hc : ((exits K).card : ℝ) * ρ {0} ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (NNReal.coe_nonneg _)) hs
  refine le_trans ?_ (gain_lower ν ρ n K hc)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right measureReal_nonneg (hf K (mem_regions.mp hK).2)) (by positivity)


theorem escape_increment (n : ℕ) (hf : LargeFlux ν) (hs : (complexity n : ℝ) * ρ {0} ≤ 1/2) :
    (field ν).real (escape n) + (1 - (field ν).real (escape n)) * ((ρ {0} : ℝ)/2) ≤
      (field (overlay ν ρ)).real (escape n) := by
  let G := ⋃ K ∈ regions n, gain n K
  let A := escape n ×ˢ (univ : Set Environment)
  have hm : MeasurableSet G :=
    (regions n).finite_toSet.measurableSet_biUnion fun K _ ↦ gain_measurable n K
  have hd : Disjoint A G := by
    apply Set.disjoint_left.mpr
    intro a ha hg
    obtain ⟨K,hK,h⟩ := mem_iUnion₂.mp hg
    exact sealed_no_escape hK (gain_sealed n K h) ha.1
  have hU : A ∪ G ⊆ joinFields ⁻¹' escape n := by
    intro a h
    rcases h with ha | hg
    · exact escape_increasing n ha.1 (fun e he ↦ by simp [joinFields,he])
    obtain ⟨K,_,hh⟩ := mem_iUnion₂.mp hg
    exact gain_escape n K hh
  have hm' := measureReal_mono (μ := (field ν).prod (field ρ)) hU (measure_ne_top _ _)
  rw [measureReal_union hd hm (measure_ne_top _ _) (measure_ne_top _ _), measureReal_prod_prod, probReal_univ, mul_one] at hm'
  have he : field (overlay ν ρ) (escape n) =
      ((field ν).prod (field ρ)) (joinFields ⁻¹' escape n) := by
    rw [← (overlay_law ν ρ).map_eq, Measure.map_apply joinFields_measurable (escape_measurable n)]
  refine le_trans (add_le_add_right (total_gain n hf hs) _) ?_
  simpa only [Measure.real, he] using hm'

theorem growth_steps (n : ℕ) (hf : LargeFlux ν) (hs : (complexity n : ℝ) * ρ {0} ≤ 1/2)
    (k : ℕ) :
    ∃ σ : ProbabilityMeasure ℝ≥0, σ {0} ≤ ν {0} + k * ρ {0} ∧ LargeFlux σ ∧
      min (1/2 : ℝ) ((k : ℝ) * ρ {0} / 4) ≤ (field σ).real (escape n) := by
  induction k with
  | zero =>
    refine ⟨ν,by simp,hf,le_trans (min_le_right ..) ?_⟩
    simp
  | succ k ih =>
    obtain ⟨σ,hh,hσ,hp⟩ := ih
    refine ⟨overlay σ ρ,?_, fun K hK ↦ (hσ K hK).trans (flux_overlay_le σ ρ K),?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (overlay_zero_le σ ρ).trans (add_le_add_left hh _)
    rcases le_or_gt (1/2 : ℝ) ((field σ).real (escape n)) with ht | ht
    · exact (min_le_left ..).trans (ht.trans ((escape_increasing n).overlay_le
        (escape_measurable n) _ _))
    have hp' := (min_le_iff.mp hp).resolve_left ht.not_ge
    refine le_trans (min_le_right ..) (le_trans ?_ (escape_increment n hσ hs))
    rw [Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (NNReal.coe_nonneg (ρ {0}))]

end Explore

end ProofAtlas.FPP.Lattice

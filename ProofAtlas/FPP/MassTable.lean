module

public import ProofAtlas.FPP.PolygonInterior

/-! # Executable rational lists of atom locations and probabilities -/

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

def massTable (P : Code) : Finset (ℚ × ℚ) :=
  (vals P).image fun q ↦ (q,mass P 1 q)

def approximateMasses (ε : ℚ) (hε : 0 < ε) : Finset (ℚ × ℚ) :=
  massTable (approximateLaw ε hε)

variable {P : Code} {u q : ℚ}

theorem mass_pos (h : valid P u) (hq : q ∈ vals P) : 0 < mass P u q := by
  induction P generalizing u with
  | nil =>
    have he : q = 1 := by simpa [vals] using hq
    simpa [mass,he] using cap_pos h
  | cons a P ih =>
    rcases a with ⟨r,y⟩
    obtain ⟨⟨hr,_⟩,hp⟩ := valid_cons.mp h
    rw [mass]
    by_cases he : y = q
    · rw [ite_eq_left he]
      apply add_pos_of_pos_of_nonneg (sub_pos.mpr hr)
      by_cases hm : q ∈ vals P
      · exact (ih hp hm).le
      · exact (mass_outside hm r).ge
    rw [ite_eq_right he,zero_add]
    exact ih hp (by simpa [vals,Ne.symm he] using hq)

theorem massTable_range (h : valid P 1) : ∀ v ∈ massTable P,
    v.1 ∈ Icc (1:ℚ) 2 ∧ 0 < v.2 := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨vals_bound h hx,mass_pos h hx⟩

theorem massTable_eval (h : valid P 1) (S : Set ℝ≥0) (hs : MeasurableSet S) :
    ((edgeLaw (X P)).val.toMeasure).real S =
      ∑ v ∈ massTable P, S.indicator (fun _ ↦ (v.2:ℝ)) (v.1:ℝ).toNNReal := by
  let A (q : ℚ) := {t | X P t = (q:ℝ)} ∩
    ((fun t ↦ (X P t).toNNReal) ⁻¹' S)
  have he : (fun t ↦ (X P t).toNNReal) ⁻¹' S = ⋃ q ∈ vals P, A q := by
    ext t
    constructor
    · intro ht
      obtain ⟨q,hq,hx⟩ := X_mem P t
      exact mem_biUnion hq ⟨hx,ht⟩
    · intro ht
      obtain ⟨_,_,hh⟩ := mem_iUnion₂.mp ht
      exact hh.2
  have hm (q : ℚ) : MeasurableSet (A q) :=
    (measurableSet_eq_fun (X_measurable P) measurable_const).inter
      ((X_measurable P).real_toNNReal hs)
  have hd : PairwiseDisjoint (vals P : Set ℚ) A := by
    intro q _ r _ hne
    exact disjoint_left.mpr fun t ht hr ↦ hne (Rat.cast_injective (α := ℝ) (ht.1.symm.trans hr.1))
  rw [← (X_bounded h).law.map_eq, Measure.real, Measure.map_apply
    (X_measurable P).real_toNNReal hs, he, ← Measure.real,
    measureReal_biUnion_finset hd (fun q _ ↦ hm q), massTable, Finset.sum_image
      (fun q _ r _ hqr ↦ congrArg Prod.fst hqr)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change Rounding.uniform.real (A q) = S.indicator (fun _ ↦ (mass P 1 q:ℝ)) (q:ℝ).toNNReal
  by_cases hq : (q:ℝ).toNNReal ∈ S
  · have hA : A q = {t | X P t = (q:ℝ)} := by
      ext t
      simp only [A,mem_inter_iff,mem_preimage,mem_ofPred_eq]
      exact ⟨And.left,fun hh ↦ ⟨hh,hh.symm ▸ hq⟩⟩
    rw [indicator_of_mem hq,hA,Rounding.uniform,
      measureReal_restrict_apply (measurableSet_eq_fun (X_measurable _) measurable_const)]
    simpa using mass_eq h q
  · have hA : A q = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht,ht'⟩
      exact hq (ht ▸ (show (X P t).toNNReal ∈ S from ht'))
    rw [hA,measureReal_empty,indicator_of_notMem hq]

theorem massTable_total (h : valid P 1) : ∑ v ∈ massTable P, v.2 = 1 := by
  have he := massTable_eval h univ MeasurableSet.univ
  apply Rat.cast_injective (α := ℝ)
  simpa using he.symm

/-- Exact finite masses with total one, together with the bound on every
measurable event in the probability convention for total variation. -/
theorem approximateMasses_spec (ε : ℚ) (hε : 0 < ε) :
    (∀ v ∈ approximateMasses ε hε, v.1 ∈ Icc (1:ℚ) 2 ∧ 0 < v.2) ∧
    (∑ v ∈ approximateMasses ε hε, v.2) = 1 ∧
    ∀ S : Set ℝ≥0, MeasurableSet S →
      |(law.val S : ℝ) - ∑ v ∈ approximateMasses ε hε,
        S.indicator (fun _ ↦ (v.2:ℝ)) (v.1:ℝ).toNNReal| < (ε:ℝ)/2 := by
  have hh := approximateLaw_valid ε hε
  refine ⟨massTable_range hh,massTable_total hh,fun S hs ↦ ?_⟩
  rw [approximateMasses,← massTable_eval hh S hs,Measure.real,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_toReal]
  exact approximateLaw_events ε hε S hs

end ProofAtlas.FPP.Exclusion

module

public import ProofAtlas.FPP.AtomRows

/-! # Every selected row brackets a bounded k-site law -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Atoms
open Rounding

variable {n k : ℕ}

theorem atomic_ae {c : Counts n} {P : ℝ≥0 → Prop}
    (h : ∀ j : Index n, (c j).val ≠ 0 → P (atom j)) :
    ∀ᵐ t ∂(atomic c), P t := by
  rw [ae_iff,atomic,Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (c j).val = 0
  · simp [coeff,hj]
  rw [Measure.smul_apply,Measure.dirac_apply, Set.indicator_of_notMem
    (show atom j ∉ {a | ¬P a} from fun hh => hh (h j hj)),smul_zero]

theorem restore_atomRow (hn : 0 < n) (hk : 0 < k) {c : {c // c ∈ enumerate n}}
    (hc : c.val ∈ atomRows k n) :
    ∃ ρ : normalizedLaws, (∃ y, (y,ρ) ∈ incidence k) ∧ Brackets (decode hn c) ρ n := by
  obtain ⟨a,ha,hc',h0⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨j,hj⟩ : ∃ j : Fin k, (∃ i, a i = 0) → a j = 0 := by
    by_cases h : ∃ i, a i = 0
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨⟨0,hk⟩,fun hh => (h hh).elim⟩
  let π := decode hn c
  let f (x : ℝ≥0) := if x = 0 then atom (a j) else x
  let y : Fin k → Iic (1 : ℝ≥0) := fun i => ⟨atom (a i),by
    rw [mem_Iic,atom,div_le_iff₀ (by positivity : 0 < (n:ℝ≥0)),one_mul]
    exact_mod_cast ha i⟩
  have hm : Measurable f := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have hu : ∀ᵐ x ∂π.val.toMeasure, ∃ i, f x = (y i).val := by
    apply atomic_ae
    intro i hi
    by_cases ht : atom i = 0
    · exact ⟨j,ite_eq_left ht⟩
    have hi' : i ≠ 0 := by rintro rfl; simp [atom] at ht
    obtain ⟨l,hl⟩ : ∃ l, i = a l := by
      by_contra! hh
      exact hi (hc' i hi' hh)
    exact ⟨l,by simp [f,ht,y,← hl]⟩
  let μ : ProbabilityMeasure ℝ≥0 := ⟨π.val.toMeasure.map f, by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hf : HasLaw f μ π.val.toMeasure := ⟨hm.aemeasurable,rfl⟩
  have hy : ∀ᵐ x ∂μ.toMeasure, ∃ i, x = (y i).val := by
    rw [← hf.map_eq, ae_map_iff hm.aemeasurable]
    · exact hu
    · simp only [ofPred_exists]
      exact MeasurableSet.iUnion fun i => measurableSet_singleton _
  have hb : ∀ᵐ x ∂μ.toMeasure, x ≤ 1 := by
    filter_upwards [hy] with x hx
    obtain ⟨i,rfl⟩ := hx
    exact (y i).property
  let ρ : normalizedLaws := ⟨μ,(momentSq_bounded hb).trans_eq (by simp)⟩
  refine ⟨ρ,⟨y,hy⟩,?_⟩
  have hid : HasLaw id π.val π.val.toMeasure := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  apply coupled_bracket hm measurable_id hf hid hn
  · exact Eventually.of_forall fun x => by by_cases hx : x = 0 <;> simp [f,hx]
  by_cases hz : ∀ i, a i ≠ 0
  · refine (measure_mono (t := {0}) ?_).trans ((zero_mass hn (π := π)
      (decode_measure hn c).symm).mp (h0 hz) |>.trans ?_)
    · intro x hx
      by_contra! h
      simp [f,show x ≠ 0 from h] at hx
    exact ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (by norm_num) zero_le)
  · push Not at hz
    have he : f = id := by
      funext x
      by_cases hx : x = 0 <;> simp [f,hj hz,hx,atom]
    rw [he]
    simp

end ProofAtlas.FPP.Lattice.Atoms

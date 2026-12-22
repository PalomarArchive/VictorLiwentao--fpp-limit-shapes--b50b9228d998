module

public import ProofAtlas.FPP.Constant
public import ProofAtlas.FPP.AtomData

/-! # Bernoulli perturbations of the diamond -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0} {X : Ω → ℝ≥0} {s : ℝ}

def boundedLaw (hX : Measurable X) (hb : ∀ᵐ ω ∂P, X ω ∈ Icc 1 M) : AdmissibleLaw := by
  let ν : ProbabilityMeasure ℝ≥0 :=
    ⟨P.map X, ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  refine ⟨ν, ?_, ?_⟩
  · have hm : ∀ᵐ x ∂ν.toMeasure, x ≤ M :=
      (ae_map_iff hX.aemeasurable measurableSet_Iic).mpr (hb.mono fun _ h => h.2)
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (momentSq_bounded hm)
  · have h0 : ν.toMeasure {0} = 0 := by
      change P.map X {0} = 0
      rw [Measure.map_apply hX (measurableSet_singleton _)]
      exact measure_eq_zero_iff_ae_notMem.mpr (hb.mono fun ω h =>
        show X ω ≠ 0 from (zero_lt_one.trans_le h.1).ne')
    simpa [ProbabilityMeasure.coeFn_def, h0] using bondThreshold_pos

theorem hasLaw_bounded (hX : Measurable X) (hb : ∀ᵐ ω ∂P, X ω ∈ Icc 1 M) :
    HasLaw X (boundedLaw hX hb).val P := ⟨hX.aemeasurable, rfl⟩

theorem diamondPoint_oneNorm (hs : s ∈ Icc (0:ℝ) 1) : oneNorm (diamondPoint s) = 1 := by
  rw [oneNorm, diamondPoint, abs_of_nonneg, abs_of_nonneg] <;>
    dsimp <;> linarith [hs.1, hs.2]

theorem one_le_lawTime {ν : AdmissibleLaw} (hX : Measurable X) (hl : HasLaw X ν.val P)
    (h : ∀ᵐ ω ∂P, 1 ≤ X ω) (hs : s ∈ Icc (0:ℝ) 1) :
    1 ≤ lawTime ν (diamondPoint s) := by
  have he := lawTime_mono measurable_const hX (hasLaw_one P) hl h (diamondPoint s)
  rwa [lawTime_unit, diamondPoint_oneNorm hs] at he

def twoWeight (p : ℝ≥0) (t : ℝ) : ℝ≥0 := if t ≤ (p : ℝ) then 1 else 2

theorem measurable_twoWeight (p : ℝ≥0) : Measurable (twoWeight p) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem one_le_twoWeight (p : ℝ≥0) (t : ℝ) : 1 ≤ twoWeight p t := by
  unfold twoWeight
  split <;> norm_num

theorem twoWeight_le (p : ℝ≥0) (t : ℝ) : twoWeight p t ≤ 2 := by
  unfold twoWeight
  split <;> norm_num

def twoPoint (p : ℝ≥0) : AdmissibleLaw :=
  boundedLaw (P := Rounding.uniform) (M := 2) (measurable_twoWeight p)
    (ae_of_all _ fun t => ⟨one_le_twoWeight p t, twoWeight_le p t⟩)

theorem hasLaw_twoWeight (p : ℝ≥0) :
    HasLaw (twoWeight p) (twoPoint p).val Rounding.uniform :=
  ⟨(measurable_twoWeight p).aemeasurable,rfl⟩

theorem one_le_twoPoint (p : ℝ≥0) (hs : s ∈ Icc (0:ℝ) 1) :
    1 ≤ lawTime (twoPoint p) (diamondPoint s) :=
  one_le_lawTime (measurable_twoWeight p) (hasLaw_twoWeight p)
    (ae_of_all _ (one_le_twoWeight p)) hs

theorem twoPoint_antitone (u : Plane) : Antitone (fun p => lawTime (twoPoint p) u) := by
  intro p q hpq
  apply lawTime_mono (measurable_twoWeight q) (measurable_twoWeight p)
    (hasLaw_twoWeight q) (hasLaw_twoWeight p) _ u
  refine ae_of_all _ fun t => ?_
  by_cases h : t ≤ (p : ℝ)
  · simp [twoWeight, h, h.trans (NNReal.coe_le_coe.mpr hpq)]
  · simpa [twoWeight, h] using twoWeight_le q t

/-- Reproduce the same two-point law by the indicator of any measurable event. -/
theorem hasLaw_twoPoint_event {p : ℝ≥0} (hp : p ≤ 1) {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (hm : P A = p) :
    HasLaw (fun ω => if ω ∈ A then (1 : ℝ≥0) else 2) (twoPoint p).val P := by
  have hmeas : Measurable (fun ω => if ω ∈ A then (1 : ℝ≥0) else 2) :=
    Measurable.ite hA measurable_const measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext B hB
  rw [← (hasLaw_twoWeight p).map_eq, Measure.map_apply hmeas hB,
    Measure.map_apply (measurable_twoWeight p) hB]
  by_cases h₁ : 1 ∈ B <;> by_cases h₂ : 2 ∈ B
  · simp [Set.preimage, twoWeight, apply_ite (fun x => x ∈ B), h₁, h₂]
  · rw [show (fun ω => if ω ∈ A then (1 : ℝ≥0) else 2) ⁻¹' B = A by
          ext ω; by_cases h : ω ∈ A <;> simp [h,h₁,h₂],
        show twoWeight p ⁻¹' B = Iic (p : ℝ) by
          ext t; by_cases h : t ≤ (p : ℝ) <;> simp [twoWeight,h,h₁,h₂],
        hm, Rounding.uniform_le hp]
  · rw [show (fun ω => if ω ∈ A then (1 : ℝ≥0) else 2) ⁻¹' B = Aᶜ by
          ext ω; by_cases h : ω ∈ A <;> simp [h,h₁,h₂],
        show twoWeight p ⁻¹' B = (Iic (p : ℝ))ᶜ by
          ext t; by_cases h : t ≤ (p : ℝ) <;> simp [twoWeight,h,h₁,h₂]
          exact lt_of_not_ge h,
        prob_compl_eq_one_sub hA, hm, prob_compl_eq_one_sub measurableSet_Iic,
        Rounding.uniform_le hp]
  · simp [Set.preimage, twoWeight, apply_ite (fun x => x ∈ B), h₁, h₂]

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.Pivotal

/-! # A common uniform field for the two coupled Bernoulli environments -/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Oriented.Sprinkling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

def urn : ProbabilityMeasure ℝ≥0 :=
  ⟨Rounding.uniform.map Real.toNNReal, ⟨by
    rw [Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩⟩

theorem coin_measurable (p : ℝ≥0) : Measurable (coin p) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem coin_law (p : ℝ≥0) : HasLaw (coin p) (twoPoint p).val urn.toMeasure := by
  have he : coin p ∘ Real.toNNReal = twoWeight p := by
    funext t
    simp only [Function.comp_apply,coin,Real.toNNReal_le_iff_le_coe,twoWeight]
  refine ⟨(coin_measurable _).aemeasurable,?_⟩
  change (Rounding.uniform.map Real.toNNReal).map (coin p) = _
  rw [Measure.map_map (coin_measurable p) continuous_real_toNNReal.measurable,he]
  exact (hasLaw_twoWeight p).map_eq

theorem sample_law {p : ℝ≥0} (_hp : p ≤ 1) : HasLaw (sample p) (field (twoPoint p).val) (field urn) :=
  field_law (coin_measurable p) (coin_law p)

theorem sample_measurable (p : ℝ≥0) : Measurable (sample p) :=
  measurable_pi_iff.mpr fun _ => (coin_measurable _).comp (measurable_pi_apply _)

theorem slot_mass {p q : ℝ≥0} (h : p ≤ q) (hq : q ≤ 1) (t : ℕ) (r : ℤ) :
    (field urn).real (slot p q t r) = (q:ℝ)-p := by
  have he : field urn (slot p q t r) = urn.toMeasure (Ioc p q) :=
    (field_eval urn (edge t r)).measure_eq (p := fun u => u ∈ Ioc p q) measurableSet_Ioc
  have hpq : Real.toNNReal ⁻¹' Ioc p q = Ioc (p:ℝ) q := by
    ext y
    simp only [mem_preimage,mem_Ioc, ← not_le,Real.toNNReal_le_iff_le_coe]
  have hs : Ioc (p:ℝ) (q:ℝ) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc (NNReal.coe_nonneg p) (by exact_mod_cast hq)
  rw [Measure.real, he]
  change ((Rounding.uniform.map Real.toNNReal) _).toReal = _
  rw [Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Ioc,hpq,
    Rounding.uniform, Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left hs,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]

theorem gate_local (p : ℝ≥0) (n t : ℕ) (r : ℤ) : localEvent (strip t) (gate p n t r) := by
  have h := atRight_local t n r
  refine ⟨h.1.preimage (sample_measurable p), fun w v he hw => h.2 (sample p w) (sample p v) ?_ hw⟩
  exact fun _ hi => congrArg (coin p) (he hi)

theorem slot_local (p q : ℝ≥0) (t : ℕ) (r : ℤ) : localEvent {edge t r} (slot p q t r) := by
  refine ⟨measurableSet_Ioc.preimage (measurable_pi_apply _),fun w v he hw => ?_⟩
  change v (edge t r) ∈ Ioc p q
  rw [← he (mem_singleton _)]
  exact hw

end ProofAtlas.FPP.Lattice.Oriented.Sprinkling

module

public import ProofAtlas.FPP.Noise

/-! # The smooth density of a finite mixture of noisy atoms -/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

variable {σ M : ℝ≥0} {ν : ProbabilityMeasure ℝ≥0}

/-- A genuine smooth density on the real line with the indicated support. -/
def SmoothDensity (ν : ProbabilityMeasure ℝ≥0) (M : ℝ≥0) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧ tsupport g ⊆ Icc 1 (M:ℝ) ∧
    ν.toMeasure.map NNReal.toReal = volume.withDensity (fun x => ENNReal.ofReal (g x))

namespace Noise

theorem map_coe (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) :
    (smoothed ν hσ).toMeasure.map NNReal.toReal =
      (ν.toMeasure.prod (law hσ).toMeasure).map (fun p => (p.1 : ℝ) + p.2) := by
  rw [← (hasLaw_smoothed ν hσ).map_eq,
    Measure.map_map NNReal.continuous_coe.measurable add_continuous.measurable]
  apply Measure.map_congr
  filter_upwards [add_mem ν hσ] with p hp
  change ((p.1 + p.2.toNNReal : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_add, Real.coe_toNNReal _ hp.1.le]

theorem translate (hσ : 0 < σ) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (law hσ).toMeasure ((fun y => a + y) ⁻¹' S) =
      ∫⁻ x in S, ENNReal.ofReal (density hσ (x-a)) := by
  have h : Measurable (fun x => ENNReal.ofReal (density hσ (x-a))) :=
    ((smooth hσ).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [← (measurePreserving_add_left volume a).setLIntegral_comp_preimage hS h]
  change (volume.withDensity (fun x => ENNReal.ofReal (density hσ x))) _ = _
  rw [withDensity_apply _ (hS.preimage (show Measurable (fun y : ℝ => a + y) by fun_prop))]
  simp only [add_sub_cancel_left]

private theorem restrict_finite (μ : Measure ℝ≥0) (S : Finset ℝ≥0) :
    μ.restrict (S : Set ℝ≥0) = ∑ x ∈ S, μ {x} • Measure.dirac x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.coe_insert, ← singleton_union, Measure.restrict_union
      (Set.disjoint_singleton_left.mpr hx) S.measurableSet, ih,
      Measure.restrict_singleton, Finset.sum_insert hx]

def mixture (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) (S : Finset ℝ≥0) (x : ℝ) : ℝ :=
  ∑ i ∈ S, (ν.toMeasure {i}).toReal * density hσ (x-i)

theorem mixture_smooth (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) (S : Finset ℝ≥0) :
    ContDiff ℝ ∞ (mixture ν hσ S) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((smooth hσ).comp (contDiff_id.sub contDiff_const))

theorem mixture_nonneg (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) (S : Finset ℝ≥0) (x : ℝ) :
    0 ≤ mixture ν hσ S x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (nonneg hσ _)

theorem mixture_support (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) {S : Finset ℝ≥0}
    (hs : ∀ i ∈ S, i ∈ Icc 1 M) : tsupport (mixture ν hσ S) ⊆ Icc 1 ((M+σ:ℝ≥0):ℝ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  obtain ⟨i,hi,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show mixture ν hσ S x ≠ 0 from hx)
  have h' := supported hσ (subset_closure
    (show density hσ (x-i) ≠ 0 from right_ne_zero_of_mul h))
  have h₁ := NNReal.coe_le_coe.mpr (hs i hi).1
  have h₂ := NNReal.coe_le_coe.mpr (hs i hi).2
  rw [NNReal.coe_one] at h₁
  rw [NNReal.coe_add]
  constructor <;> linarith [h'.1,h'.2]

theorem mixture_eq (hσ : 0 < σ) {S : Finset ℝ≥0} (hs : ∀ᵐ x ∂ν.toMeasure, x ∈ S) :
    (smoothed ν hσ).toMeasure.map NNReal.toReal =
      volume.withDensity (fun x => ENNReal.ofReal (mixture ν hσ S x)) := by
  have hμ : ν.toMeasure = ∑ i ∈ S, ν.toMeasure {i} • Measure.dirac i := by
    rw [← restrict_finite]
    exact (Measure.restrict_eq_self_of_ae_mem hs).symm
  ext A hA
  have hm : Measurable (fun p : ℝ≥0 × ℝ => (p.1 : ℝ) + p.2) := by fun_prop
  rw [map_coe, Measure.map_apply hm hA, Measure.prod_apply (hA.preimage hm),
    withDensity_apply _ hA]
  conv_lhs => rw [hμ,lintegral_finsetSum_measure]
  have he (x : ℝ) : ENNReal.ofReal (mixture ν hσ S x) =
      ∑ i ∈ S, ν.toMeasure {i} * ENNReal.ofReal (density hσ (x-i)) := by
    rw [mixture, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg ENNReal.toReal_nonneg (nonneg hσ _))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [he]
  have hm' (i : ℝ≥0) : Measurable (fun x : ℝ => ENNReal.ofReal (density hσ (x-i))) :=
    ((smooth hσ).continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [lintegral_finsetSum S
    (f := fun i x => ν.toMeasure {i} * ENNReal.ofReal (density hσ (x-i)))
    (fun i _ => measurable_const.mul (hm' i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, lintegral_const_mul _ (hm' i)]
  exact congrArg _ (translate hσ i hA)

end Noise

theorem smoothed_density {k : ℕ} (hσ : 0 < σ) (hf : FewAtoms ν k)
    (hb : ∀ᵐ x ∂ν.toMeasure, x ∈ Icc 1 M) : SmoothDensity (smoothed ν hσ) (M+σ) := by
  classical
  obtain ⟨S,_,hS⟩ := hf
  let T := S.filter (· ∈ Icc 1 M)
  have ht : ∀ᵐ x ∂ν.toMeasure, x ∈ T := by
    filter_upwards [hb,mem_ae_iff.mpr hS] with x hx hx'
    exact Finset.mem_filter.mpr ⟨hx',hx⟩
  exact ⟨_, Noise.mixture_smooth ν hσ T, Noise.mixture_nonneg ν hσ T,
    Noise.mixture_support _ _ (fun _ h => (Finset.mem_filter.mp h).2), Noise.mixture_eq hσ ht⟩

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.TwoPoint
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Adding independent smooth noise to a bounded edge law

A normalized bump centered at σ/2 has compact support in (0,σ). Couple
the original edge with the noisy edge on a product probability space.
The smoothed law varies weakly continuously with the input measure.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff

variable {σ M : ℝ≥0}

namespace Noise

def bump (hσ : 0 < σ) : ContDiffBump ((σ:ℝ)/2) :=
  ⟨σ/8,σ/4,by positivity,by linarith [NNReal.coe_pos.mpr hσ]⟩

def density (hσ : 0 < σ) : ℝ → ℝ := (bump hσ).normed volume

theorem smooth (hσ : 0 < σ) : ContDiff ℝ ∞ (density hσ) := (bump hσ).contDiff_normed

theorem nonneg (hσ : 0 < σ) (x : ℝ) : 0 ≤ density hσ x := (bump hσ).nonneg_normed x

theorem supported (hσ : 0 < σ) : tsupport (density hσ) ⊆ Ioo (0:ℝ) σ := by
  rw [density, ContDiffBump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -((σ:ℝ)/4) ≤ _ ∧ _ ≤ (σ:ℝ)/4 at hx
  constructor <;> linarith [NNReal.coe_pos.mpr hσ,hx.1,hx.2]

def law (hσ : 0 < σ) : ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (density hσ x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,density,
      ← ofReal_integral_eq_lintegral_ofReal (bump hσ).integrable_normed
        (ae_of_all _ (nonneg hσ)),ContDiffBump.integral_normed,ENNReal.ofReal_one]⟩⟩

theorem law_mem (hσ : 0 < σ) : ∀ᵐ y ∂(law hσ).toMeasure, y ∈ Ioo (0:ℝ) σ := by
  unfold law
  refine (ae_withDensity_iff (smooth hσ).continuous.measurable.ennreal_ofReal).mpr ?_
  exact ae_of_all _ fun y hy => supported hσ (subset_closure
    (show density hσ y ≠ 0 by intro h; simp [h] at hy))

def add (p : ℝ≥0 × ℝ) : ℝ≥0 := p.1 + p.2.toNNReal

theorem add_continuous : Continuous add := continuous_fst.add
  (continuous_real_toNNReal.comp continuous_snd)

theorem add_mem (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) :
    ∀ᵐ p ∂ν.toMeasure.prod (law hσ).toMeasure, p.2 ∈ Ioo (0:ℝ) σ :=
  Measure.quasiMeasurePreserving_snd.ae (law_mem hσ)

theorem add_le (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) :
    ∀ᵐ p ∂ν.toMeasure.prod (law hσ).toMeasure, add p ≤ p.1 + σ := by
  filter_upwards [add_mem ν hσ] with p hp
  exact add_le_add le_rfl ((Real.toNNReal_le_iff_le_coe).mpr hp.2.le)

theorem hasLaw_fst (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) :
    HasLaw Prod.fst ν (ν.toMeasure.prod (law hσ).toMeasure) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [Measure.map_fst_prod,measure_univ,one_smul]

end Noise

def smoothed (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) : ProbabilityMeasure ℝ≥0 :=
  (ν.prod (Noise.law hσ)).map Noise.add

theorem continuous_smoothed (hσ : 0 < σ) :
    Continuous (fun ν => smoothed ν hσ) :=
  (ProbabilityMeasure.continuous_map Noise.add_continuous).comp
    (ProbabilityMeasure.continuous_prod.comp
      (continuous_id.prodMk (continuous_const (y := Noise.law hσ))))

theorem hasLaw_smoothed (ν : ProbabilityMeasure ℝ≥0) (hσ : 0 < σ) :
    HasLaw Noise.add (smoothed ν hσ) (ν.toMeasure.prod (Noise.law hσ).toMeasure) :=
  ⟨Noise.add_continuous.measurable.aemeasurable,rfl⟩

theorem smoothed_bounded {ν : ProbabilityMeasure ℝ≥0} (hσ : 0 < σ)
    (hb : ∀ᵐ x ∂ν.toMeasure, x ∈ Icc 1 M) :
    ∀ᵐ x ∂(smoothed ν hσ).toMeasure, x ∈ Icc 1 (M+σ) := by
  rw [← (hasLaw_smoothed ν hσ).map_eq]
  refine (ae_map_iff Noise.add_continuous.measurable.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [Noise.add_le ν hσ, Measure.quasiMeasurePreserving_fst.ae hb] with p hp hx
  exact ⟨hx.1.trans (le_self_add),hp.trans (add_le_add hx.2 le_rfl)⟩

/-- The output profile changes by at most a factor 1+σ, uniformly in direction. -/
theorem lawTime_smoothed {ν ρ : AdmissibleLaw} (hσ : 0 < σ)
    (hρ : ρ.val = smoothed ν.val hσ) (hb : ∀ᵐ x ∂ν.val.toMeasure, 1 ≤ x) (u : Plane) :
    lawTime ν u ≤ lawTime ρ u ∧ lawTime ρ u ≤ (1+(σ:ℝ)) * lawTime ν u := by
  have h₁ := Noise.hasLaw_fst ν.val hσ
  have h₂ := hasLaw_smoothed ν.val hσ
  rw [← hρ] at h₂
  refine ⟨lawTime_mono measurable_fst Noise.add_continuous.measurable h₁ h₂
    (ae_of_all _ fun _ => le_self_add) u,?_⟩
  have h : ∀ᵐ p ∂ν.val.toMeasure.prod (Noise.law hσ).toMeasure,
      (1+σ)⁻¹ * Noise.add p ≤ p.1 := by
    filter_upwards [Noise.add_le ν.val hσ,Measure.quasiMeasurePreserving_fst.ae hb] with p hp hx
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ≥0) < 1+σ),add_mul,one_mul]
    exact hp.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hx))
  have e := lawTime_compare Noise.add_continuous.measurable measurable_fst h₂ h₁ h u
  rwa [NNReal.coe_inv,NNReal.coe_add,NNReal.coe_one, inv_mul_le_iff₀ (by positivity)] at e

end ProofAtlas.FPP.Lattice

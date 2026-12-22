module

public import ProofAtlas.FPP.Rounding

/-! # Scale normalization for the finite four-sample moment class

The expectation defining the deterministic time constant on integer vectors
is taken in the original law, before rescaling. This file relates it to the
seminorm constructed on the normalized family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {ν : ProbabilityMeasure ℝ≥0}

/-- Dilation of edge times by c. -/
def scale (ν : ProbabilityMeasure ℝ≥0) (c : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ν.map (fun x ↦ c * x)

theorem scale_law (ν : ProbabilityMeasure ℝ≥0) (c : ℝ≥0) :
    MeasurePreserving (fun x ↦ c * x) ν.toMeasure (scale ν c).toMeasure :=
  ⟨measurable_id.const_mul c, rfl⟩

theorem scale_scale (ν : ProbabilityMeasure ℝ≥0) (c d : ℝ≥0) :
    scale (scale ν c) d = scale ν (d*c) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hd : Measurable (fun x : ℝ≥0 ↦ d*x) := by fun_prop
  have hc : Measurable (fun x : ℝ≥0 ↦ c*x) := by fun_prop
  simp only [scale, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hd hc]
  congr 1
  ext x
  simp [mul_assoc]

theorem scale_one (ν : ProbabilityMeasure ℝ≥0) : scale ν 1 = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [scale]

theorem scale_zero_mass (ν : ProbabilityMeasure ℝ≥0) {c : ℝ≥0} (hc : 0 < c) :
    scale ν c {0} = ν {0} := by
  have h : Measurable (fun x : ℝ≥0 ↦ c*x) := by fun_prop
  rw [scale, ProbabilityMeasure.map_apply ν h.aemeasurable
    (measurableSet_singleton _)]
  congr 1
  ext x
  simp [hc.ne']

theorem momentSq_scale (ν : ProbabilityMeasure ℝ≥0) (c : ℝ≥0) :
    momentSq (scale ν c) = ↑(c^2) * momentSq ν := by
  have h : MeasurePreserving (fun (x : Fin 4 → ℝ≥0) i ↦ c * x i) (fourSamples ν)
      (fourSamples (scale ν c)) :=
    measurePreserving_pi (fun _ : Fin 4 ↦ ν.toMeasure)
      (fun _ : Fin 4 ↦ (scale ν c).toMeasure) (fun _ ↦ scale_law ν c)
  have hf : Measurable (fun t ↦ (↑(minFour t ^ 2) : ℝ≥0∞)) := by fun_prop
  unfold momentSq
  rw [← h.lintegral_comp hf, ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro t
  have heq : minFour (fun i ↦ c * t i) = c * minFour t := by
    simp only [minFour, mul_min_of_nonneg _ _ (show 0 ≤ c from zero_le)]
  simp only [heq, mul_pow, ENNReal.coe_mul]

/-- The square-root scale is used only for laws with finite moment. -/
def momentScale (ν : ProbabilityMeasure ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt (momentSq ν).toNNReal

theorem momentScale_sq (hfin : momentSq ν ≠ ∞) :
    ↑(momentScale ν ^ 2) = momentSq ν := by
  rw [momentScale, NNReal.sq_sqrt, ENNReal.coe_toNNReal hfin]

theorem momentScale_scale (ν : ProbabilityMeasure ℝ≥0) (c : ℝ≥0) :
    momentScale (scale ν c) = c * momentScale ν := by
  rw [momentScale, momentSq_scale, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe,
    NNReal.sqrt_mul, NNReal.sqrt_sq]
  rfl

theorem momentScale_le_one (ν : normalizedLaws) : momentScale ν.val ≤ 1 := by
  apply (sq_le_sq₀ zero_le zero_le).mp
  rw [momentScale, NNReal.sq_sqrt, one_pow]
  simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top (show momentSq ν.val ≤ 1 from ν.property)

theorem momentScale_pos (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) :
    0 < momentScale ν := by
  apply NNReal.sqrt_pos.mpr
  refine ENNReal.toNNReal_pos ?_ hfin
  intro hzero
  have hf : Measurable (fun t ↦ (↑(minFour t ^ 2) : ℝ≥0∞)) := by fun_prop
  have ha := (lintegral_eq_zero_iff hf).mp hzero
  have htail : (fourSamples ν).toMeasure {t | 0 < minFour t} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ha)
    intro t ht
    have hp : 0 < minFour t := ht
    exact ne_of_gt (ENNReal.coe_pos.mpr (pow_pos hp 2))
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, fourSamples_tail,
    ENNReal.coe_eq_zero] at htail
  have hpn : ν (Ioi 0) = 0 := by simpa using htail
  have hcomp : ({0} : Set ℝ≥0)ᶜ = Ioi 0 := by ext; simp [pos_iff_ne_zero]
  have he : ν.toMeasure {0} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_singleton _), hcomp,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hpn, ENNReal.coe_zero]
  exact h0.ne (ENNReal.coe_injective (by rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_one, he]))

theorem momentSq_unit (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) :
    momentSq (scale ν (momentScale ν)⁻¹) = 1 := by
  have hp := momentScale_pos hfin h0
  rw [momentSq_scale, ← momentScale_sq hfin, ← ENNReal.coe_mul,
    ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, ENNReal.coe_one]

/-- Normalize a nondegenerate finite-moment law without changing its zero atom. -/
def normalize (ν : ProbabilityMeasure ℝ≥0) (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) :
    normalizedLaws :=
  ⟨scale ν (momentScale ν)⁻¹, (momentSq_unit hfin h0).le⟩

theorem scale_normalize (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) :
    scale (normalize ν hfin h0).val (momentScale ν) = ν := by
  unfold normalize
  rw [scale_scale, mul_inv_cancel₀ (momentScale_pos hfin h0).ne', scale_one]

theorem normalize_zero_mass (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) :
    (normalize ν hfin h0).val {0} = ν {0} :=
  scale_zero_mass _ (inv_pos.mpr (momentScale_pos hfin h0))

theorem scale_momentSq_finite (ρ : normalizedLaws) (c : ℝ≥0) :
    momentSq (scale ρ.val c) ≠ ∞ := by
  rw [momentSq_scale]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ρ.property)

theorem scale_momentScale_le (ρ : normalizedLaws) (c : ℝ≥0) :
    momentScale (scale ρ.val c) ≤ c := by
  rw [momentScale_scale]
  exact mul_le_of_le_one_right zero_le (momentScale_le_one ρ)

theorem Trip.scale_cost {b : ℕ} {x y : Vertex} {t : ℝ≥0} {w : Bond → ℝ≥0}
    (h : Trip b w x y t) (c : ℝ≥0) :
    Trip b (fun e ↦ c * w e) x y (c * t) := by
  induction h with
  | stay hx => rw [mul_zero]; exact Trip.stay hx
  | step hx hy hxy => exact Trip.step hx hy hxy
  | append _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.append ih₂

theorem passageTime_scale_le {c : ℝ≥0} (hc : 0 < c) (z : Vertex) (w : Bond → ℝ≥0) :
    passageTime z (fun e ↦ c * w e) ≤ c * passageTime z w := by
  rw [mul_comm, ← div_le_iff₀ hc]
  apply le_csInf (costSet_nonempty _ _)
  rintro t ⟨b, ht⟩
  rw [div_le_iff₀ hc, mul_comm]
  exact passageTime_le (ht.scale_cost _)

theorem passageTime_scale {c : ℝ≥0} (hc : 0 < c) (z : Vertex) (w : Bond → ℝ≥0) :
    passageTime z (fun e ↦ c * w e) = c * passageTime z w := by
  apply le_antisymm (passageTime_scale_le hc z w)
  have h := passageTime_scale_le (inv_pos.mpr hc) z (fun e ↦ c * w e)
  simp only [inv_mul_cancel_left₀ hc.ne'] at h
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_right h c

/-- Infinite-volume expectation in an arbitrary law, defined without any
choice of normalization. -/
def rawMean (ν : ProbabilityMeasure ℝ≥0) (z : Vertex) : ℝ≥0∞ :=
  ∫⁻ w, ↑(passageTime z w) ∂field ν

theorem rawMean_scale (ν : ProbabilityMeasure ℝ≥0) {c : ℝ≥0} (hc : 0 < c) (z : Vertex) :
    rawMean (scale ν c) z = c * rawMean ν z := by
  have h : Measurable (fun x : ℝ≥0 ↦ c*x) := by fun_prop
  have hl := field_law h (scale_law ν c).hasLaw
  have hf := (passageTime_upperSemicontinuous z).measurable.coe_nnreal_ennreal
  unfold rawMean
  rw [← hl.lintegral_comp hf.aemeasurable, ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro w
  simp only [Function.comp_def, passageTime_scale hc, ENNReal.coe_mul]

theorem rawMean_finite (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) (z : Vertex) :
    rawMean ν z ≠ ∞ := by
  rw [← scale_normalize hfin h0, rawMean_scale _ (momentScale_pos hfin h0)]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (expected_ne_top _ _)

theorem tendsto_rawMean_div (hfin : momentSq ν ≠ ∞) (h0 : ν {0} < 1) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ (rawMean ν (n • z)).toReal / n) atTop
      (𝓝 ((momentScale ν : ℝ) * timeConstant (normalize ν hfin h0) z)) := by
  refine ((tendsto_meanTime_div (normalize ν hfin h0) z).const_mul (momentScale ν : ℝ)).congr ?_
  intro n
  have h := rawMean_scale (normalize ν hfin h0).val (momentScale_pos hfin h0) (n • z)
  rw [scale_normalize] at h
  rw [h, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
  rfl

end ProofAtlas.FPP.Lattice

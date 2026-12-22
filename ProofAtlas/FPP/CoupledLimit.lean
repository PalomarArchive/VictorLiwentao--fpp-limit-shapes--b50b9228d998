module

public import ProofAtlas.FPP.TwoPoint

/-! # Continuity of time constants along bounded coupled perturbations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0} {X : Ω → ℝ≥0} {ν : AdmissibleLaw}

omit [IsProbabilityMeasure P] in
theorem normalize_bound (hl : HasLaw X ν.val P) (hb : ∀ᵐ ω ∂P, X ω ≤ M) :
    scale ν.val M⁻¹ ∈ normalizedLaws := by
  have hX : ∀ᵐ t ∂ν.val.toMeasure, t ≤ M :=
    (hl.ae_iff (measurableSet_setOfPred.mp measurableSet_Iic)).mp hb
  change momentSq (scale ν.val M⁻¹) ≤ 1
  rw [momentSq_scale]
  refine (mul_le_mul_right (momentSq_bounded hX) _).trans ?_
  rw [← ENNReal.coe_mul, ← mul_pow]
  exact ENNReal.coe_le_one_iff.mpr (pow_le_one₀ zero_le inv_mul_le_one)

theorem planeTime_tendsto {α : Type*} {l : Filter α} {ρ : normalizedLaws} {laws : α → normalizedLaws}
    (h : Tendsto laws l (𝓝 ρ)) (u : Plane) :
    Tendsto (fun i => planeTime (laws i) u) l (𝓝 (planeTime ρ u)) := by
  by_cases hu : u = 0
  · simp [hu, planeTime_zero, tendsto_const_nhds]
  have hp := norm_pos_iff.mpr hu
  let v : Direction := ⟨‖u‖⁻¹ • u, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  have he (σ : normalizedLaws) : planeTime σ u = ‖u‖ * profile σ v := by
    rw [profile, ← abs_of_nonneg (norm_nonneg u), ← planeTime_smul]
    exact congrArg _ (smul_inv_smul₀ hp.ne' u).symm
  simp_rw [he]
  exact ((profile_continuous.tendsto (ρ,v)).comp
    (h.prodMk_nhds tendsto_const_nhds)).const_mul _

theorem lawTime_tendsto_coupled {Y : ℕ → Ω → ℝ≥0} {laws : ℕ → AdmissibleLaw}
    (hM : 0 < M) (hl : HasLaw X ν.val P) (hb : ∀ᵐ ω ∂P, X ω ≤ M)
    (hlaws : ∀ n, HasLaw (Y n) (laws n).val P) (hbound : ∀ n, ∀ᵐ ω ∂P, Y n ω ≤ M)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) (u : Plane) :
    Tendsto (fun n => lawTime (laws n) u) atTop (𝓝 (lawTime ν u)) := by
  let ρ : normalizedLaws := ⟨_,normalize_bound hl hb⟩
  let seq : ℕ → normalizedLaws := fun n => ⟨_,normalize_bound (hlaws n) (hbound n)⟩
  have ht' : Tendsto seq atTop (𝓝 ρ) := by
    rw [tendsto_subtype_rng, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have he {τ : AdmissibleLaw} {Z : Ω → ℝ≥0} (hz : HasLaw Z τ.val P) :
        (∫ x, f x ∂(scale τ.val M⁻¹).toMeasure) = ∫ ω, f (M⁻¹ * Z ω) ∂P :=
      (((scale_law τ.val M⁻¹).hasLaw.comp hz).integral_comp
        f.continuous.aestronglyMeasurable).symm
    change Tendsto (fun n => ∫ x, f x ∂(scale (laws n).val M⁻¹).toMeasure) _
      (𝓝 (∫ x, f x ∂(scale ν.val M⁻¹).toMeasure))
    simp_rw [he hl, he (hlaws _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
    · exact fun n => (f.continuous.aestronglyMeasurable.comp_aemeasurable
        (((scale_law (laws n).val M⁻¹).hasLaw.comp (hlaws n)).aemeasurable))
    · filter_upwards [ht] with ω hω
      exact (f.continuous.tendsto _).comp (hω.const_mul _)
  have he (τ : ProbabilityMeasure ℝ≥0) : τ = scale (scale τ M⁻¹) M := by
    rw [scale_scale, mul_inv_cancel₀ hM.ne', scale_one]
  rw [lawTime_scaled ν ρ hM (he _) u]
  refine ((planeTime_tendsto ht' u).const_mul (M : ℝ)).congr fun n => ?_
  exact (lawTime_scaled (laws n) (seq n) hM (he _) u).symm

theorem twoPoint_continuous (u : Plane) :
    Continuous (fun p => lawTime (twoPoint p) u) := by
  apply SeqContinuous.continuous
  intro p q hp
  apply lawTime_tendsto_coupled (M := 2) (by norm_num) (hasLaw_twoWeight q)
    (ae_of_all _ (twoWeight_le q)) (fun n => hasLaw_twoWeight (p n))
    (fun n => ae_of_all _ (twoWeight_le (p n))) _ u
  have hq : ∀ᵐ t ∂Rounding.uniform, t ≠ (q : ℝ) := by
    rw [ae_iff]
    simp [Rounding.uniform]
  have hp' : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hp
  filter_upwards [hq] with t ht
  refine tendsto_const_nhds.congr' ?_
  rcases ht.lt_or_gt with h | h
  · filter_upwards [hp'.eventually (lt_mem_nhds h)] with n hn
    simp [twoWeight,h.le, (show t < (p n : ℝ) from hn).le]
  · filter_upwards [hp'.eventually (gt_mem_nhds h)] with n hn
    simp [twoWeight,h.not_ge,(show (p n : ℝ) < t from hn).not_ge]

end ProofAtlas.FPP.Lattice

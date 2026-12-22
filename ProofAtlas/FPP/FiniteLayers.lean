module

public import ProofAtlas.FPP.NoiseDensity
public import ProofAtlas.FPP.Thresholds

/-!
# The finite law built from nested jumps

The same uniform random number drives every jump. The subsets of
active jumps form a chain, so j jumps give at most j+1 values even
with arbitrary ordering or coincident thresholds.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

variable {M σ : ℝ≥0}

theorem hasLaw_self (ν : ProbabilityMeasure ℝ≥0) : HasLaw id ν ν.toMeasure :=
  ⟨measurable_id.aemeasurable,Measure.map_id⟩

theorem bounded_admissible {ν : ProbabilityMeasure ℝ≥0}
    (hb : ∀ᵐ x ∂ν.toMeasure, x ∈ Icc 1 M) :
    momentSq ν ≠ ∞ ∧ ν {0} < bondThreshold := by
  have he : (boundedLaw measurable_id hb).val = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  exact he ▸ (boundedLaw measurable_id hb).property

/-- Jointly bounded weakly continuous laws give continuous time constants. -/
theorem continuous_time_bounded {α : Type*} [TopologicalSpace α] (hM : 0 < M)
    {μ : α → AdmissibleLaw} (hc : Continuous (fun z => (μ z).val))
    (hb : ∀ z, ∀ᵐ x ∂(μ z).val.toMeasure, x ≤ M) (u : Plane) :
    Continuous (fun z => lawTime (μ z) u) := by
  let ρ : α → normalizedLaws := fun z =>
    ⟨_,normalize_bound (ν := μ z) (hasLaw_self _) (hb z)⟩
  have hρ : Continuous ρ := continuous_induced_rng.mpr
    ((ProbabilityMeasure.continuous_map (show Continuous (fun x : ℝ≥0 => M⁻¹ * x) by
      fun_prop)).comp hc)
  have he (z : α) : lawTime (μ z) u = (M:ℝ) * planeTime (ρ z) u := by
    apply lawTime_scaled _ _ hM
    change _ = scale (scale _ M⁻¹) _
    rw [scale_scale,mul_inv_cancel₀ hM.ne',scale_one]
  simp_rw [he]
  exact continuous_iff_continuousAt.mpr fun z => (planeTime_tendsto (hρ.tendsto z) u).const_mul _

namespace Layers

variable {j : ℕ} (h : ℝ≥0) (t p : Fin j → ℝ≥0)

def jump (t p : ℝ≥0) (r : ℝ) : ℝ≥0 := if (p:ℝ) < r then t else 0

def value (r : ℝ) : ℝ≥0 := 1 + h + ∑ i, jump (t i) (p i) r

def cap : ℝ≥0 := 1 + h + ∑ i, t i

theorem measurable_jump (t p : ℝ≥0) : Measurable (jump t p) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_value : Measurable (value h t p) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun _ _ => measurable_jump _ _)

theorem jump_le (t p : ℝ≥0) (r : ℝ) : jump t p r ≤ t := by
  unfold jump
  split <;> simp

theorem value_mem (r : ℝ) : value h t p r ∈ Icc 1 (cap h t) :=
  ⟨(le_self_add.trans le_self_add), add_le_add le_rfl
    (Finset.sum_le_sum fun _ _ => jump_le _ _ _)⟩

def law : AdmissibleLaw :=
  boundedLaw (P := Rounding.uniform) (measurable_value h t p) (ae_of_all _ (value_mem h t p))

theorem hasLaw_value : HasLaw (value h t p) (law h t p).val Rounding.uniform :=
  ⟨(measurable_value _ _ _).aemeasurable,rfl⟩

theorem law_mem : ∀ᵐ x ∂(law h t p).val.toMeasure, x ∈ Icc 1 (cap h t) :=
  ((hasLaw_value h t p).ae_iff (measurableSet_setOfPred.mp measurableSet_Icc)).mp
    (ae_of_all _ (value_mem h t p))

theorem few_atoms : FewAtoms (law h t p).val (j+1) := by
  classical
  let A (r : ℝ) := Finset.univ.filter fun i => (p i:ℝ) < r
  let S := (Finset.univ : Finset (Finset (Fin j))).filter (· ∈ range A)
  let F (I : Finset (Fin j)) := 1 + h + ∑ i ∈ I, t i
  have hm : Monotone A := fun _ _ h _ hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans_le h⟩
  have hS : S.card ≤ j+1 := by
    rw [← Finset.card_range (j+1)]
    refine Finset.card_le_card_of_injOn Finset.card (fun I _ => ?_) ?_
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using (Finset.card_le_univ I)))
    · intro I hI J hJ he
      obtain ⟨r,rfl⟩ := (Finset.mem_filter.mp hI).2
      obtain ⟨s,rfl⟩ := (Finset.mem_filter.mp hJ).2
      rcases le_total r s with h | h
      · exact Finset.eq_of_subset_of_card_le (hm h) he.ge
      · exact (Finset.eq_of_subset_of_card_le (hm h) he.le).symm
  refine ⟨S.image F, Finset.card_image_le.trans hS,mem_ae_iff.mp ?_⟩
  refine ((hasLaw_value h t p).ae_iff (measurableSet_setOfPred.mp
    (S.image F).measurableSet)).mp (ae_of_all _ fun r => ?_)
  change value h t p r ∈ S.image F
  refine Finset.mem_image.mpr ⟨A r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,rfl⟩⟩, ?_⟩
  unfold F A
  rw [Finset.sum_filter]
  rfl

def noisy (hσ : 0 < σ) : AdmissibleLaw :=
  ⟨_, bounded_admissible (smoothed_bounded hσ (law_mem h t p))⟩

theorem noisy_smooth (hσ : 0 < σ) : SmoothDensity (noisy h t p hσ).val (cap h t + σ) :=
  smoothed_density hσ (few_atoms h t p) (law_mem h t p)

theorem noisy_mem (hσ : 0 < σ) : ∀ᵐ x ∂(noisy h t p hσ).val.toMeasure, x ∈ Icc 1 (cap h t + σ) :=
  smoothed_bounded hσ (law_mem h t p)

theorem noisy_time (hσ : 0 < σ) (u : Plane) :
    lawTime (law h t p) u ≤ lawTime (noisy h t p hσ) u ∧
      lawTime (noisy h t p hσ) u ≤ (1+(σ:ℝ)) * lawTime (law h t p) u :=
  lawTime_smoothed hσ rfl ((law_mem h t p).mono fun _ hx => hx.1) u

theorem jump_tendsto {t p : ℕ → ℝ≥0} {a b : ℝ≥0} (ht : Tendsto t atTop (𝓝 a))
    (hp : Tendsto p atTop (𝓝 b)) :
    ∀ᵐ r ∂Rounding.uniform, Tendsto (fun n => jump (t n) (p n) r) atTop (𝓝 (jump a b r)) := by
  have hz : ∀ᵐ r ∂Rounding.uniform, r ≠ (b : ℝ) := by rw [ae_iff]; simp [Rounding.uniform]
  have hp' := (NNReal.continuous_coe.tendsto _).comp hp
  filter_upwards [hz] with r hr
  rcases hr.lt_or_gt with h | h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp'.eventually (lt_mem_nhds h)] with n hn
    simp [jump,h.asymm,(show r < (p n : ℝ) from hn).asymm]
  · rw [jump,ite_eq_left h]
    refine ht.congr' ?_
    filter_upwards [hp'.eventually (gt_mem_nhds h)] with n hn
    simp [jump,(show (p n : ℝ) < r from hn)]

theorem value_tendsto {H : ℕ → ℝ≥0} {T P : ℕ → Fin j → ℝ≥0}
    (hh : Tendsto H atTop (𝓝 h)) (ht : Tendsto T atTop (𝓝 t)) (hp : Tendsto P atTop (𝓝 p)) :
    ∀ᵐ r ∂Rounding.uniform, Tendsto (fun n => value (H n) (T n) (P n) r) atTop
      (𝓝 (value h t p r)) := by
  have h₀ := ae_all_iff.mpr fun i => jump_tendsto (tendsto_pi_nhds.mp ht i)
    (tendsto_pi_nhds.mp hp i)
  filter_upwards [h₀] with r hr
  exact (tendsto_const_nhds.add hh).add (tendsto_finsetSum _ fun i _ => hr i)

abbrev Params (j : ℕ) := ℝ≥0 × (Fin j → ℝ≥0) × (Fin j → ℝ≥0)

theorem continuous_law :
    Continuous (fun z : Params j => (law z.1 z.2.1 z.2.2).val) := by
  apply SeqContinuous.continuous
  intro z y hz
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (w : Params j) :
      (∫ x, f x ∂(law w.1 w.2.1 w.2.2).val.toMeasure) =
        ∫ r, f (value w.1 w.2.1 w.2.2 r) ∂Rounding.uniform :=
    ((hasLaw_value _ _ _).integral_comp f.continuous.aestronglyMeasurable).symm
  change Tendsto (fun n => ∫ x, f x ∂(law (z n).1 (z n).2.1 (z n).2.2).val.toMeasure) _
    (𝓝 (∫ x, f x ∂(law y.1 y.2.1 y.2.2).val.toMeasure))
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (μ := Rounding.uniform) (fun _ => ‖f‖) ?_
    (integrable_const _) (fun n => ae_of_all _ fun r => f.norm_coe_le_norm _) ?_
  · exact fun n => (f.continuous.measurable.comp (measurable_value _ _ _)).aestronglyMeasurable
  · have hh := hz.fst_nhds
    have ht := hz.snd_nhds.fst_nhds
    have hp := hz.snd_nhds.snd_nhds
    filter_upwards [value_tendsto _ _ _ hh ht hp] with r hr
    exact (f.continuous.tendsto _).comp hr

variable {α : Type*} [TopologicalSpace α] {H : α → ℝ≥0} {T P : α → Fin j → ℝ≥0}

theorem continuous_time (hh : Continuous H) (ht : Continuous T) (hp : Continuous P)
    (hM : 0 < M) (hb : ∀ z, cap (H z) (T z) ≤ M) (u : Plane) :
    Continuous (fun z => lawTime (law (H z) (T z) (P z)) u) :=
  continuous_time_bounded (μ := fun z => law (H z) (T z) (P z)) hM
    (continuous_law.comp (hh.prodMk (ht.prodMk hp)))
    (fun z => (law_mem _ _ _).mono fun _ hx => hx.2.trans (hb z)) u

theorem continuous_noisy_time (hσ : 0 < σ) (hh : Continuous H) (ht : Continuous T)
    (hp : Continuous P) (hM : 0 < M) (hb : ∀ z, cap (H z) (T z) ≤ M) (u : Plane) :
    Continuous (fun z => lawTime (noisy (H z) (T z) (P z) hσ) u) :=
  continuous_time_bounded (μ := fun z => noisy (H z) (T z) (P z) hσ)
    (M := M+σ) (by positivity)
    ((continuous_smoothed hσ).comp (continuous_law.comp (hh.prodMk (ht.prodMk hp))))
    (fun z => (noisy_mem _ _ _ hσ).mono fun _ hx => hx.2.trans (add_le_add (hb z) le_rfl)) u

end Layers
end ProofAtlas.FPP.Lattice

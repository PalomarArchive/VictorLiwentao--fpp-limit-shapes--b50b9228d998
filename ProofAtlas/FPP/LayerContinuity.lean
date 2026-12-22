module

public import ProofAtlas.FPP.LayerResponse

/-! # Product continuity of the coupled layers and of the directional data -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

variable {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {X : α → ℝ → ℝ} {B : Set α}

theorem continuous_edgeLaw (hX : ∀ a ∈ B, Bounded (X a))
    (hc : ∀ t, ContinuousOn (fun a ↦ X a t) B) :
    ContinuousOn (fun a ↦ edgeLaw (X a)) B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply SeqContinuous.continuous
  intro a b ha
  rw [tendsto_subtype_rng, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (u : B) :
      (∫ x, f x ∂(edgeLaw (X u.val)).val.toMeasure) =
      ∫ t, f (X u.val t).toNNReal ∂Rounding.uniform :=
    ((hX u.val u.property).law.integral_comp f.continuous.aestronglyMeasurable).symm
  change Tendsto (fun n ↦ ∫ x, f x ∂(edgeLaw (X (a n).val)).val.toMeasure) _
    (𝓝 (∫ x, f x ∂(edgeLaw (X b.val)).val.toMeasure))
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) _
    (integrable_const _) (fun n ↦ ae_of_all _ fun t ↦ f.norm_coe_le_norm _)
  · refine ae_of_all _ fun t ↦ ?_
    exact (f.continuous.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp
      (((hc t).domRestrict.tendsto _).comp ha))
  · exact fun n ↦ (f.continuous.aestronglyMeasurable.comp_aemeasurable
      (hX _ (a n).property).law.aemeasurable)

theorem continuous_sample (hX : ∀ a ∈ B, Bounded (X a))
    (hc : ∀ t, ContinuousOn (fun a ↦ X a t) B) {M : ℝ} (hM : 0 < M)
    (hu : ∀ a ∈ B, ∀ t, X a t ≤ M) (s : ℝ) :
    ContinuousOn (fun a ↦ sample (X a) s) B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply SeqContinuous.continuous
  intro a b ha
  have hb (u : B) : ∀ᵐ t ∂Rounding.uniform, (X u.val t).toNNReal ≤ M.toNNReal :=
    ae_of_all _ fun t ↦ Real.toNNReal_le_toNNReal (hu u.val u.property t)
  exact lawTime_tendsto_coupled (laws := fun n ↦ edgeLaw (X (a n).val))
    (Real.toNNReal_pos.mpr hM) (hX _ b.property).law (hb b)
    (fun n ↦ (hX _ (a n).property).law) (fun n ↦ hb (a n))
    (ae_of_all _ fun t ↦ (continuous_real_toNNReal.tendsto _).comp
      (((hc t).domRestrict.tendsto _).comp ha)) (diamondPoint s)

namespace Samples
variable {A : Initial} (S : Samples A) {τ : ℕ → ℝ}

theorem full_law_continuous (hτ : ∀ i, 0 < τ i) (hs : Summable τ) :
    ContinuousOn (fun b ↦ edgeLaw (S.full τ b)) (enlargedCube ℕ) :=
  continuous_edgeLaw (fun _ ↦ S.full_bounded hτ hs) (S.full_continuous hτ hs)

theorem full_sample_continuous (hτ : ∀ i, 0 < τ i) (hs : Summable τ) (s : ℝ) :
    ContinuousOn (fun b ↦ sample (S.full τ b) s) (enlargedCube ℕ) := by
  have hge : 0 ≤ ∑' j,τ j := tsum_nonneg (fun i ↦ (hτ i).le)
  apply continuous_sample (fun _ ↦ S.full_bounded hτ hs) (S.full_continuous hτ hs)
    (M := 2 + 3 * ∑' j, τ j) (by positivity)
  intro b hb t
  exact (S.full_range hτ hs hb t).2.trans (add_le_add_left (A.bound t).2 _)

end Samples
end ProofAtlas.FPP.Interpolation

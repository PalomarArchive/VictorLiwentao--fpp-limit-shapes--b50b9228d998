module

public import ProofAtlas.FPP.LayerFit
public import Mathlib.Topology.MetricSpace.Closeds

/-! # The Hausdorff topology on the interpolated shapes -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

def compactShape (ν : AdmissibleLaw) : NonemptyCompacts Plane :=
  ⟨⟨limitShape ν,limitShape_compact ν⟩,0,by simp [limitShape,lawTime_zero]⟩

theorem time_of_shape_inclusion {ν ρ : AdmissibleLaw} (h : limitShape ν ⊆ limitShape ρ)
    (u : Plane) : lawTime ρ u ≤ lawTime ν u := by
  by_cases h0 : u = 0
  · simp [h0,lawTime_zero]
  have hp := lawTime_pos ν h0
  have hu : (lawTime ν u)⁻¹ • u ∈ limitShape ν := by
    change lawTime ν _ ≤ 1
    rw [lawTime_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hh : lawTime ρ ((lawTime ν u)⁻¹ • u) ≤ 1 := h hu
  rwa [lawTime_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one] at hh

theorem time_of_compactShape_eq {ν ρ : AdmissibleLaw} (h : compactShape ν = compactShape ρ) :
    lawTime ν = lawTime ρ := by
  have he : limitShape ν = limitShape ρ := congrArg (fun K : NonemptyCompacts Plane ↦ (K : Set Plane)) h
  exact funext fun u ↦ (time_of_shape_inclusion he.ge u).antisymm
    (time_of_shape_inclusion he.le u)

end ProofAtlas.FPP.Lattice
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

variable {X Y : ℝ → ℝ} {d : ℝ}

theorem Bounded.norm_le (hx : Bounded X) (u : Plane) : ‖u‖ ≤ lawTime (edgeLaw X) u := by
  have hl := lawTime_mono measurable_const hx.meas.real_toNNReal
    (hasLaw_one Rounding.uniform) hx.law
    (ae_of_all _ fun t ↦ Real.one_le_toNNReal.mpr (hx.lower t)) u
  rw [lawTime_unit,oneNorm] at hl
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))).trans hl

theorem Bounded.near_point (hx : Bounded X) (hy : Bounded Y) (hd : 0 ≤ d)
    (h : ∀ t, Y t ≤ X t + d) (u : Plane) (hu : u ∈ limitShape (edgeLaw X)) :
    ∃ v ∈ limitShape (edgeLaw Y), dist u v ≤ d := by
  have hp : 0 < 1+d := by positivity
  have hl : ∀ᵐ t ∂Rounding.uniform,
      (1+d).toNNReal⁻¹ * (Y t).toNNReal ≤ (X t).toNNReal := by
    refine ae_of_all _ fun t ↦ NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hp.le,
      Real.coe_toNNReal _ (hy.nonneg _), Real.coe_toNNReal _ (hx.nonneg _),inv_mul_le_iff₀ hp,
      add_mul,one_mul]
    exact (h t).trans (add_le_add_right (le_mul_of_one_le_right hd (hx.lower t)) _)
  have hc := lawTime_compare hy.meas.real_toNNReal hx.meas.real_toNNReal hy.law hx.law hl u
  rw [NNReal.coe_inv,Real.coe_toNNReal _ hp.le] at hc
  refine ⟨(1+d)⁻¹ • u,?_,?_⟩
  · change lawTime (edgeLaw Y) _ ≤ 1
    rw [lawTime_smul,abs_of_pos (inv_pos.mpr hp)]
    exact hc.trans hu
  · have hn : ‖u‖ ≤ 1 := (hx.norm_le u).trans hu
    rw [dist_eq_norm, show u - (1+d)⁻¹ • u = (d/(1+d)) • u by
      rw [show d/(1+d) = 1-(1+d)⁻¹ by field_simp; ring,sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ d/(1+d))]
    exact (mul_le_of_le_one_right (by positivity) hn).trans (div_le_self hd (by linarith))

theorem Bounded.shape_dist (hx : Bounded X) (hy : Bounded Y) (hd : 0 ≤ d)
    (h : ∀ t, |X t - Y t| ≤ d) :
    dist (compactShape (edgeLaw X)) (compactShape (edgeLaw Y)) ≤ d := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  exact hausdorffDist_le_of_mem_dist hd
    (hx.near_point hy hd (fun t ↦ by linarith [(abs_le.mp (h t)).1]))
    (hy.near_point hx hd (fun t ↦ by linarith [(abs_le.mp (h t)).2]))

namespace Samples
variable {A : Initial} (S : Samples A) {τ b c : ℕ → ℝ}

private theorem diff_le (hτ : ∀ i, 0 < τ i) (hb : b ∈ cube ℕ) (hc : c ∈ cube ℕ)
    (j : ℕ) : τ j * |b j - c j| ≤ τ j :=
  mul_le_of_le_one_right (hτ j).le (cube_bound hb hc j)

theorem full_dist (hτ : ∀ i, 0 < τ i) (hs : Summable τ) (hb : b ∈ cube ℕ) (hc : c ∈ cube ℕ) :
    dist (compactShape (edgeLaw (S.full τ b))) (compactShape (edgeLaw (S.full τ c))) ≤
      ∑' i, τ i * |b i - c i| := by
  have ht := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hτ i).le (abs_nonneg _)) (diff_le hτ hb hc) hs
  apply (S.full_bounded hτ hs (cube_le hb)).shape_dist (S.full_bounded hτ hs (cube_le hc))
    (tsum_nonneg (fun i ↦ mul_nonneg (hτ i).le (abs_nonneg _)))
  intro t
  have h := S.term_summable hτ hs (cube_le hb) t
  have k := S.term_summable hτ hs (cube_le hc) t
  rw [full,full,add_sub_add_left_eq_sub, ← h.tsum_sub k, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (h.sub k).norm).trans
    ((h.sub k).norm.tsum_le_tsum (fun i ↦ ?_) ht)
  rw [Real.norm_eq_abs,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (hτ _),
    abs_of_nonneg (S.flag_bound _ _).1]
  exact mul_le_of_le_one_right (mul_nonneg (hτ i).le (abs_nonneg _)) (S.flag_bound _ _).2

theorem full_shape_continuous (hτ : ∀ i, 0 < τ i) (hs : Summable τ) :
    ContinuousOn (fun b ↦ compactShape (edgeLaw (S.full τ b))) (cube ℕ) := by
  intro b hb
  have hc : ContinuousOn (fun c ↦ ∑' i, τ i * |c i - b i|) (cube ℕ) := by
    apply continuousOn_tsum _ hs
    · intro i c hc
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hτ i).le (abs_nonneg _))]
      exact diff_le hτ hc hb i
    · intro i
      fun_prop
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have ht := hc b hb
  simp only [ContinuousWithinAt, sub_self, abs_zero, mul_zero, tsum_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ dist_nonneg) (eventually_mem_nhdsWithin.mono
      fun _ hc ↦ S.full_dist hτ hs hc hb)

end Samples
end ProofAtlas.FPP.Interpolation

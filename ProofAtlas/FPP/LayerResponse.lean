module

public import ProofAtlas.FPP.Layers

/-! # Concave finite responses and summable perturbations -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

theorem convex_domain (ι : Type) : Convex ℝ (domain ι) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    change 0 < a*x.1 i + b*y.1 i
    rcases ha.eq_or_lt with h | h
    · rw [← h,zero_mul,zero_add]
      exact mul_pos (by linarith) (hy.1 i)
    exact add_pos_of_pos_of_nonneg (mul_pos h (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

namespace Samples

variable {A : Initial} (S : Samples A)

theorem layer_affine (j : ℕ) (x y : (Fin j → ℝ) × ℝ) {u v : ℝ} (h : u+v=1)
    (t : ℝ) :
    u * S.layer j x t + v * S.layer j y t = S.layer j (u • x + v • y) t := by
  change _ = A.X t + (∑ i : Fin j, (u*x.1 i + v*y.1 i) * S.flag i t) +
    (u*x.2 + v*y.2) * S.flag j t
  simp only [layer, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination A.X t * h

theorem response_concave (j : ℕ) : ConcaveOn ℝ (domain (Fin j)) (S.response j) := by
  refine ⟨convex_domain _,?_⟩
  intro x hx y hy u v hu hv huv
  have h := (S.layer_bounded hx).sample_weighted (S.layer_bounded hy)
    (S.layer_bounded (convex_domain _ hx hy hu hv huv)) hu hv
    (fun t ↦ (S.layer_affine j x y huv t).le) (S.s j)
  simp only [response,smul_eq_mul]
  linarith

theorem regular : Regular S.response := by
  refine ⟨S.response_concave, fun j a ha ↦ sub_eq_zero.mpr (S.layer_contact ha),?_⟩
  intro j a ha t ht
  have hx : (a,t) ∈ domain (Fin j) := ⟨ha,ht.le⟩
  have hy : (a,0) ∈ domain (Fin j) := ⟨ha,le_rfl⟩
  refine ⟨sub_pos.mpr (S.layer_noncontact hx ht),?_⟩
  have hle (w : ℝ) : S.layer j (a,t) w ≤ S.layer j (a,0) w + t := by
    simp only [layer,zero_mul,add_zero]
    exact add_le_add_right (mul_le_of_le_one_right ht.le (S.flag_bound j w).2) _
  have h := (S.layer_bounded hx).sample_increase (S.layer_bounded hy) ht.le hle (S.s j)
  rw [S.layer_contact ha,mul_one] at h
  unfold response
  linarith

variable {τ b : ℕ → ℝ}

theorem term_bound (hτ : ∀ j, 0 < τ j) (hb : b ∈ enlargedCube ℕ) (j : ℕ) (t : ℝ) :
    τ j * b j * S.flag j t ∈ Icc 0 (3*τ j) := by
  have hj := mul_nonneg (hτ j).le (show 0 ≤ b j by linarith [hb.1 j])
  refine ⟨mul_nonneg hj (S.flag_bound j t).1,
    (mul_le_of_le_one_right hj (S.flag_bound j t).2).trans ?_⟩
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left (hb.2 j) (hτ j).le

theorem term_summable (hτ : ∀ j, 0 < τ j) (hs : Summable τ) (hb : b ∈ enlargedCube ℕ)
    (t : ℝ) : Summable (fun j ↦ τ j * b j * S.flag j t) :=
  Summable.of_nonneg_of_le (fun j ↦ (S.term_bound hτ hb j t).1)
    (fun j ↦ (S.term_bound hτ hb j t).2) (hs.mul_left 3)

theorem tail_bound (hτ : ∀ j, 0 < τ j) (hs : Summable τ) (hb : b ∈ enlargedCube ℕ)
    (k : ℕ) (t : ℝ) :
    (∑' j, τ (j+k) * b (j+k) * S.flag (j+k) t) ∈ Icc 0 (3 * ∑' j, τ (j+k)) := by
  refine ⟨tsum_nonneg fun j ↦ (S.term_bound hτ hb (j+k) t).1,?_⟩
  rw [← tsum_mul_left]
  exact ((summable_nat_add_iff k).mpr (S.term_summable hτ hs hb t)).tsum_le_tsum
    (fun j ↦ (S.term_bound hτ hb (j+k) t).2) (((summable_nat_add_iff k).mpr hs).mul_left 3)

theorem full_range (hτ : ∀ j, 0 < τ j) (hs : Summable τ) (hb : b ∈ enlargedCube ℕ)
    (t : ℝ) : S.full τ b t ∈ Icc (A.X t) (A.X t + 3 * ∑' i, τ i) := by
  have ht := S.tail_bound hτ hs hb 0 t
  simp only [Nat.add_zero] at ht
  exact ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩

theorem full_bounded (hτ : ∀ j, 0 < τ j) (hs : Summable τ) (hb : b ∈ enlargedCube ℕ) :
    Bounded (S.full τ b) := by
  refine ⟨?_,fun t ↦ (A.bound t).1.trans (S.full_range hτ hs hb t).1,
    2+3*∑' j,τ j,fun t ↦ (S.full_range hτ hs hb t).2.trans (add_le_add_left (A.bound t).2 _)⟩
  have h (j : ℕ) : Measurable (fun t ↦ τ j*b j*S.flag j t) :=
    measurable_const.mul (S.flag_meas _)
  exact A.meas.add (Measurable.tsum h)

theorem full_continuous (hτ : ∀ j, 0 < τ j) (hs : Summable τ) (t : ℝ) :
    ContinuousOn (fun b ↦ S.full τ b t) (enlargedCube ℕ) := by
  apply continuousOn_const.add
  apply continuousOn_tsum _ (hs.mul_left 3)
  · intro j b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (S.term_bound hτ hb j t).1]
    exact (S.term_bound hτ hb j t).2
  · intro j
    fun_prop

theorem full_affine (hτ : ∀ j, 0 < τ j) (hs : Summable τ)
    {c : ℕ → ℝ} (hb : b ∈ enlargedCube ℕ) (hc : c ∈ enlargedCube ℕ)
    {u v : ℝ} (h : u+v=1) (t : ℝ) :
    u*S.full τ b t + v*S.full τ c t = S.full τ (u • b + v • c) t := by
  have he (j : ℕ) : τ j * (u • b + v • c) j * S.flag j t =
      u * (τ j * b j * S.flag j t) + v * (τ j * c j * S.flag j t) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  unfold full
  simp_rw [he]
  rw [((S.term_summable hτ hs hb t).mul_left u).tsum_add
    ((S.term_summable hτ hs hc t).mul_left v), tsum_mul_left, tsum_mul_left]
  linear_combination A.X t * h

end Samples
end ProofAtlas.FPP.Interpolation

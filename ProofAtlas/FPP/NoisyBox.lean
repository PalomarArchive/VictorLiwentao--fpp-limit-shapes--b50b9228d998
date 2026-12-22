module

public import ProofAtlas.FPP.Miranda
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # A common target box before and after smoothing -/

@[expose] public section
open Filter Set Topology
open scoped NNReal

namespace ProofAtlas.FPP

variable {ι : Type*} [Fintype ι] {a b c d : ι → ℝ} {f : (ι → ℝ) → (ι → ℝ)}

theorem box_targets (hab : ∀ i, a i < b i) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ c i)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → d i ≤ f x i)
    {y : ι → ℝ} (hy : y ∈ Icc c d) : ∃ x ∈ Icc a b, f x = y := by
  obtain ⟨x,hx,he⟩ := miranda_weak (f := fun x => f x - y) (fun i => (hab i).le)
    (hf.sub continuousOn_const)
    (fun x hx i hi => sub_nonpos.mpr ((hl x hx i hi).trans (hy.1 i)))
    (fun x hx i hi => sub_nonneg.mpr ((hy.2 i).trans (hr x hx i hi)))
  exact ⟨x,hx,sub_eq_zero.mp he⟩

theorem noisy_box {g : ℝ≥0 → (ι → ℝ) → (ι → ℝ)} {δ : ℝ≥0}
    (hδ : 0 < δ) (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (hf : ContinuousOn f (Icc a b)) (hg : ∀ σ, 0 < σ → ContinuousOn (g σ) (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ c i)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → d i ≤ f x i)
    (hs : ∀ σ, 0 < σ → ∀ x ∈ Icc a b, ∀ i, f x i ≤ g σ x i ∧
      g σ x i ≤ (1+(σ:ℝ)) * f x i) :
    ∃ σ : ℝ≥0, 0 < σ ∧ σ < δ ∧ ∃ A B : ι → ℝ, (∀ i, A i < B i) ∧
      ∀ y ∈ Icc A B, (∃ x ∈ Icc a b, f x = y) ∧ (∃ x ∈ Icc a b, g σ x = y) := by
  let A := fun i => (c i+d i)/2
  have hc (i) : c i < A i := by unfold A; linarith [hcd i]
  have hd (i) : A i < d i := by unfold A; linarith [hcd i]
  have hsmall : ∀ᶠ σ : ℝ≥0 in 𝓝[>] 0, ∀ i, (1+(σ:ℝ))*c i < A i := by
    rw [eventually_all]
    intro i
    have h : Continuous (fun σ : ℝ≥0 => (1+(σ:ℝ))*c i) := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hc i))
  obtain ⟨σ,hσ,hσ',hs'⟩ := ((show ∀ᶠ σ : ℝ≥0 in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and hsmall)).exists
  refine ⟨σ,hσ,hσ',A,d,hd,fun y hy => ⟨box_targets hab hf hl hr
    ⟨fun i => (hc i).le.trans (hy.1 i),hy.2⟩, box_targets hab (hg σ hσ) ?_ ?_ hy⟩⟩
  · intro x hx i hi
    exact ((hs σ hσ x hx i).2.trans
      (mul_le_mul_of_nonneg_left (hl x hx i hi) (by positivity))).trans (hs' i).le
  intro x hx i hi
  exact (hr x hx i hi).trans (hs σ hσ x hx i).1

end ProofAtlas.FPP

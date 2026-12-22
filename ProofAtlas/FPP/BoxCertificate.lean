module

public import ProofAtlas.FPP.OpenBox

/-!
# Finite certificates based on extreme vertices of the input faces

The observation map is monotone in the coordinates h, tᵢ and −pᵢ.
Thus only the greatest vertex of each lower face and the least vertex
of each upper face are needed. Strict inequalities leave space for the
same target box after adding independent smooth noise.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Layers

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {j : ℕ} {S : Slot j → ℝ} {ε : ℝ≥0} {a b A B : Input j}

theorem jump_mono {t t' p p' : ℝ≥0} (ht : t ≤ t') (hp : p' ≤ p) (r : ℝ) :
    jump t p r ≤ jump t' p' r := by
  unfold jump
  split
  next h =>
    rw [ite_eq_left ((NNReal.coe_le_coe.mpr hp).trans_lt h)]
    exact ht
  exact zero_le

theorem base_mono : Monotone (base (j := j)) :=
  fun _ _ h => Real.toNNReal_mono (h none)

theorem size_mono : Monotone (size (j := j)) :=
  fun _ _ h i => Real.toNNReal_mono (h (odd i))

theorem prob_anti : Antitone (prob (j := j)) :=
  fun _ _ h i => Real.toNNReal_mono (neg_le_neg (h (even i)))

theorem cap_mono : Monotone (fun x : Input j => cap (base x) (size x)) :=
  fun _ _ h => add_le_add (add_le_add le_rfl (base_mono h))
    (Finset.sum_le_sum fun i _ => size_mono h i)

theorem samples_mono (S : Slot j → ℝ) : Monotone (samples S) := by
  intro x y h i
  apply lawTime_mono (measurable_value _ _ _) (measurable_value _ _ _)
    (hasLaw_value _ _ _) (hasLaw_value _ _ _)
  exact ae_of_all _ fun r => add_le_add (add_le_add le_rfl (base_mono h))
    (Finset.sum_le_sum fun k _ => jump_mono (size_mono h k) (prob_anti h k) r)

theorem vertex_lower {x : Input j} (hx : x ∈ Icc a b)
    (i : Slot j) (he : x i = a i) :
    samples S x i ≤ samples S (Function.update b i (a i)) i := by
  refine samples_mono S (fun r => ?_) i
  by_cases h : r = i
  · subst r
    simp [he]
  rw [Function.update_of_ne h]
  exact hx.2 r

theorem vertex_upper {x : Input j} (hx : x ∈ Icc a b)
    (i : Slot j) (he : x i = b i) :
    samples S (Function.update a i (b i)) i ≤ samples S x i := by
  refine samples_mono S (fun r => ?_) i
  by_cases h : r = i
  · subst r
    simp [he]
  rw [Function.update_of_ne h]
  exact hx.1 r

theorem realize_vertices (ha : ∀ i, a i < b i) (hc : cap (base b) (size b) ≤ 2)
    (hr : cap (base b) (size b) < 1 + ε) (_hA : ∀ i, A i < B i)
    (hl : ∀ i, samples S (Function.update b i (a i)) i < A i)
    (hu : ∀ i, B i < samples S (Function.update a i (b i)) i) :
    ∀ y ∈ Icc A B, (∃ ν : AdmissibleLaw, FewAtoms ν.val (j+1) ∧
      (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+ε)) ∧ ∀ i, lawTime ν (diamondPoint (S i)) = y i) ∧
    (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) ∧
      ∀ i, lawTime ν (diamondPoint (S i)) = y i) := by
  obtain ⟨δ,hδ,hd⟩ := exists_pos_add_of_lt' hr
  have hsmall : ∀ᶠ σ : ℝ≥0 in 𝓝[>] 0, ∀ i, (1+(σ:ℝ)) *
      samples S (Function.update b i (a i)) i < A i := by
    rw [eventually_all]
    intro i
    have h : Continuous (fun σ : ℝ≥0 => (1+(σ:ℝ))*samples S (Function.update b i (a i)) i) :=
      by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hl i))
  obtain ⟨σ,hσ,hσ',hs⟩ := ((show ∀ᶠ σ : ℝ≥0 in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and hsmall)).exists
  have ht : ContinuousOn (samples S) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i => continuous_time (base_continuous.comp continuous_subtype_val)
      (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
      (M := 2) (by norm_num) (fun z => (cap_mono z.property.2).trans hc) (diamondPoint (S i))
  have ht' : ContinuousOn (samplesNoisy S σ) (Icc a b) := by
    unfold samplesNoisy
    simp only [dite_eq_left hσ]
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i => continuous_noisy_time hσ (base_continuous.comp continuous_subtype_val)
      (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
      (M := 2) (by norm_num) (fun z => (cap_mono z.property.2).trans hc) (diamondPoint (S i))
  have hu' (x) (hx : x ∈ Icc a b) (i) (hi : x i = b i) : B i ≤ samples S x i :=
    (hu i).le.trans (vertex_upper hx i hi)
  intro y hy
  constructor
  · obtain ⟨x,hx,he⟩ := box_targets ha ht
      (fun _ hx i he => (vertex_lower hx i he).trans (hl i).le) hu' hy
    refine ⟨law (base x) (size x) (prob x),few_atoms _ _ _,?_,fun i => congrFun he i⟩
    filter_upwards [law_mem (base x) (size x) (prob x)] with t h
    exact ⟨h.1,h.2.trans ((cap_mono hx.2).trans hr.le)⟩
  · have h₁ (x) (hx : x ∈ Icc a b) (i) (hi : x i = a i) : samplesNoisy S σ x i ≤ A i :=
      ((sample_comparison S hσ x i).2.trans
        (mul_le_mul_of_nonneg_left (vertex_lower hx i hi) (by positivity))).trans (hs i).le
    obtain ⟨x,hx,he⟩ := box_targets ha ht' h₁ (fun x hx i he =>
      (hu' x hx i he).trans (sample_comparison S hσ x i).1) hy
    refine ⟨noisy (base x) (size x) (prob x) hσ,(noisy_smooth _ _ _ hσ).mono ?_,?_⟩
    · exact (add_le_add (cap_mono hx.2) hσ'.le).trans_eq hd
    intro i
    have he' := congrFun he i
    rwa [samplesNoisy,dite_eq_left hσ] at he'

end ProofAtlas.FPP.Lattice.Layers

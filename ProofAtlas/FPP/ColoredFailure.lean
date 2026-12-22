module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Combinatorics.Pigeonhole

/-! # Uniform joint failure estimate for finite-range block fields

One color class contains at least a reciprocal fraction of the marked
vertices. Independence inside this class suffices, with no assumptions
on dependence between classes or stationarity of the individual events.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {V A Ω : Type*} [MeasurableSpace Ω]

theorem joint_failure [Fintype A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : V → Set Ω) (color : V → A) {r : ℝ≥0∞} (hr : r ≤ 1)
    (ind : ∀ c, iIndepSet (fun x : {x // color x = c} => (G x.val)ᶜ) μ)
    (rare : ∀ x, μ ((G x)ᶜ) ≤ r ^ Fintype.card A)
    (S : Finset V) : μ (⋂ x ∈ S, (G x)ᶜ) ≤ r ^ S.card := by
  classical
  rcases S.eq_empty_or_nonempty with hs | ⟨v,_⟩
  · simp [hs]
  let : Nonempty A := ⟨color v⟩
  have hbig : ∃ c : A, S.card ≤ Fintype.card A * (S.filter fun x => color x = c).card := by
    by_contra! hn
    have h := sum_lt_sum_of_nonempty univ_nonempty fun c _ => hn c
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter S univ color, sum_const,
      card_univ, smul_eq_mul] at h
    simp at h
  obtain ⟨c,hc⟩ := hbig
  let T := S.filter fun x => color x = c
  let f : ↥T → {x // color x = c} := fun x => ⟨x.val, (mem_filter.mp x.property).2⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun j : {x // color x = c} => j.val) h)
  have hs : (⋂ x ∈ S, (G x)ᶜ) ⊆ ⋂ i ∈ (univ : Finset ↥T), (G (f i).val)ᶜ := by
    refine fun ω h => Set.mem_iInter₂.mpr fun i _ => ?_
    exact Set.mem_iInter₂.mp h i.val (mem_filter.mp i.property).1
  have hprob := ((ind c).precomp hf).meas_biInter univ
  apply (measure_mono hs).trans
  simp only [Function.comp_apply] at hprob
  rw [hprob]
  apply (prod_le_prod (fun i _ => rare (f i).val)).trans
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul]
  exact pow_le_pow_of_le_one zero_le hr hc

theorem joint_failure_square {D : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : V → Set Ω) (color : V → Fin D × Fin D) {r : ℝ≥0∞} (hr : r ≤ 1)
    (ind : ∀ c, iIndepSet (fun x : {x // color x = c} => (G x.val)ᶜ) μ)
    (rare : ∀ x, μ ((G x)ᶜ) ≤ r ^ (D^2))
    (S : Finset V) : μ (⋂ x ∈ S, (G x)ᶜ) ≤ r ^ S.card := by
  exact joint_failure μ G color hr ind (by simpa only [Fintype.card_prod,Fintype.card_fin,sq]
    using rare) S

end ProofAtlas.FPP.Lattice

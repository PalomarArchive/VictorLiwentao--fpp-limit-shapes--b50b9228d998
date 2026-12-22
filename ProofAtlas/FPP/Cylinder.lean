module

public import ProofAtlas.FPP.TwoPoint
public import ProofAtlas.FPP.Coupling

/-! # Continuity of every finite cylinder probability under a two-point law

Generate all thresholds from the same independent uniform samples. Except
on a null set, the entries on a prescribed finite set eventually agree
with their limiting values. The indicator then converges even if the set
itself has a large topological boundary.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem twoPoint_cylinder {G : Set (Bond → ℝ≥0)} (S : Finset Bond)
    (hG : MeasurableSet G) (h : ∀ w v : Bond → ℝ≥0,
      (∀ e ∈ S, w e = v e) → (w ∈ G ↔ v ∈ G)) :
    Continuous (fun p : ℝ≥0 => field (twoPoint p).val G) := by
  classical
  let X := fun p (w : Bond → ℝ) => twoWeight p ∘ w
  let A := fun p => X p ⁻¹' G
  let P := draws Rounding.uniform
  have hX (p) : Measurable (X p) := measurable_pi_iff.mpr fun e =>
    (measurable_twoWeight p).comp (measurable_pi_apply e)
  have hA (p) : MeasurableSet (A p) := hG.preimage (hX p)
  have he (p) : field (twoPoint p).val G = ∫⁻ w, (A p).indicator 1 w ∂P := by
    rw [lintegral_indicator_one (hA p), ← (field_law (measurable_twoWeight p)
      (hasLaw_twoWeight p)).map_eq, Measure.map_apply (hX p) hG]
  apply SeqContinuous.continuous
  intro p q hp
  simp only [he]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.indicator (hA (p n))) ?_ ?_ ?_
  · intro n
    exact ae_of_all _ fun w => by simp only [Set.indicator_apply,Pi.one_apply]; split <;> simp
  · simp [P]
  have hq : ∀ᵐ t ∂Rounding.uniform, t ≠ (q : ℝ) := by
    rw [ae_iff]
    simp [Rounding.uniform]
  have hne : ∀ᵐ w ∂P, ∀ e, w e ≠ (q : ℝ) := by
    apply ae_all_iff.mpr
    intro e
    have hl := (measurePreserving_eval_infinitePi (fun _ : Bond => Rounding.uniform) e).hasLaw
    exact (hl.ae_iff (p := fun t => t ≠ (q:ℝ)) (measurableSet_setOfPred.mp
      (measurableSet_singleton (q:ℝ)).compl)).mpr hq
  have hp' : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hp
  filter_upwards [hne] with w hw
  have ht : ∀ᶠ n in atTop, ∀ e ∈ S, X (p n) w e = X q w e := by
    apply (eventually_all_finset S).mpr
    intro e _
    rcases (hw e).lt_or_gt with he | he
    · filter_upwards [hp'.eventually (lt_mem_nhds he)] with n hn
      simp [X,twoWeight,he.le,(show w e < (p n:ℝ) from hn).le]
    · filter_upwards [hp'.eventually (gt_mem_nhds he)] with n hn
      simp [X,twoWeight,he.not_ge,(show (p n:ℝ) < w e from hn).not_ge]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht] with n hn
  have he : w ∈ A (p n) ↔ w ∈ A q := h _ _ hn
  simp only [Set.indicator_apply, he]

end ProofAtlas.FPP.Lattice

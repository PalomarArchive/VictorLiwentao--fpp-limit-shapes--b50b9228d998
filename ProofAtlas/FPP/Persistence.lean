module

public import ProofAtlas.FPP.Certificate
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Persistence of strict lower certificates in the weak topology -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- A closed event depending on finitely many bonds has an upper
semicontinuous probability under changes of the common law. -/
theorem localEvent.upperSemicontinuous {S : Set Bond} {E : Set (Bond → ℝ≥0)}
    (h : localEvent S E) (hS : S.Finite) (hE : IsClosed E) :
    UpperSemicontinuous (fun ν : ProbabilityMeasure ℝ≥0 => field ν E) := by
  classical
  let : Fintype S := hS.fintype
  let fill (u : S → ℝ≥0) (e : Bond) := if he : e ∈ S then u ⟨e, he⟩ else 0
  have hc : Continuous fill := by
    apply continuous_pi_iff.mpr
    intro e
    by_cases he : e ∈ S
    · simp only [fill, dite_eq_left he]
      exact continuous_apply _
    · simp only [fill, dite_eq_right he]
      exact continuous_const
  let F := fill ⁻¹' E
  have hF : IsClosed F := hE.preimage hc
  let law (ν : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure (S → ℝ≥0) :=
    ProbabilityMeasure.pi fun _ => ν
  have hcont : Continuous law := by unfold law; fun_prop
  have heq (ν : ProbabilityMeasure ℝ≥0) : field ν E = (law ν).toMeasure F := by
    have hp : HasLaw (fun w (e : S) => w e) (law ν) (field ν) :=
      ((field_indep ν).precomp (Subtype.val_injective (p := fun e => e ∈ S))).hasLaw_pi
        (μ := fun _ => ν.toMeasure) (fun e => field_eval ν e)
    have hset : E = {w | (fun e : S => w e.val) ∈ F} := by
      ext w
      have hx : Set.EqOn w (fill fun i => w i.val) S := fun i hi => by simp [fill, hi]
      exact ⟨h.2 _ _ hx, h.2 _ _ hx.symm⟩
    rw [hset]
    exact hp.measure_eq (p := fun u => u ∈ F) hF.measurableSet
  simp_rw [heq]
  intro ν B hb
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hcont.tendsto ν) hF).trans_lt hb)

/-- The event for a fixed test remains strictly below the certificate
threshold in a weak neighborhood of a passing law, even with atoms. -/
theorem crossing_persists {ν : ProbabilityMeasure ℝ≥0} {H ℓ : ℕ}
    {q : Plane →ₗ[ℝ] ℝ} {δ : ℝ} {B : ℝ≥0∞}
    (h : field ν (crossing H ℓ q δ) < B) :
    ∀ᶠ ν' in 𝓝 ν, field ν' (crossing H ℓ q δ) < B := by
  have hc : IsClosed (badCell H ℓ q δ 0) := by
    apply (crossing_closed _ _ _ _).preimage
    exact continuous_pi_iff.mpr fun _ => continuous_apply _
  have hup := (badCell_local H ℓ q δ 0).upperSemicontinuous
    (bondsIn_finite (enlarged_finite _ _ _)) hc
  simp_rw [badCell_measure] at hup
  exact hup ν B h

end ProofAtlas.FPP.Lattice

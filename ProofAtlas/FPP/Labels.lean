module

public import ProofAtlas.FPP.LawNorm

/-! # Labelled finite laws and bounded parameter patches -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

/-- Atom positions and probabilities. Repeated positions are allowed. -/
abbrev LabelData (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

variable {k : ℕ}

def Labelled (ν : AdmissibleLaw) (u : LabelData k) : Prop :=
  (∀ i, 0 ≤ u.1 i) ∧ (∀ i, 0 ≤ u.2 i) ∧ ∑ i, u.2 i = 1 ∧
    ν.val.toMeasure = ∑ i, ENNReal.ofReal (u.2 i) • Measure.dirac (u.1 i).toNNReal

/-- The parameter restrictions of Lemma 6.1. -/
def LabelPatch (M b : ℝ) (a ρ : ℝ≥0) (ν : AdmissibleLaw) (u : LabelData k) : Prop :=
  Labelled ν u ∧ (∀ i, u.1 i ≤ M) ∧ (∀ i, b ≤ u.2 i) ∧ ν.val (Iio a) ≤ ρ

theorem Labelled.unique {ν ν' : AdmissibleLaw} {u : LabelData k}
    (h : Labelled ν u) (h' : Labelled ν' u) : ν = ν' :=
  Subtype.ext (ProbabilityMeasure.toMeasure_injective (h.2.2.2.trans h'.2.2.2.symm))

theorem LabelPatch.nonempty {M b : ℝ} {a ρ : ℝ≥0} {ν : AdmissibleLaw} {u : LabelData k}
    (h : LabelPatch M b a ρ ν u) : 0 < k := by
  by_contra! hk
  have hsum := h.1.2.2.1
  have he : k = 0 := by omega
  subst k
  simp at hsum

theorem LabelData.location_dist (u v : LabelData k) (i : Fin k) :
    |u.1 i - v.1 i| ≤ dist u v := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist u.1 v.1 i).trans (by rw [Prod.dist_eq]; exact le_max_left ..)

theorem LabelData.prob_dist (u v : LabelData k) (i : Fin k) :
    |u.2 i - v.2 i| ≤ dist u v := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist u.2 v.2 i).trans (by rw [Prod.dist_eq]; exact le_max_right ..)


end ProofAtlas.FPP.Lattice

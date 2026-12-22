module

public import ProofAtlas.FPP.Sprinkling
public import ProofAtlas.FPP.ThresholdAxis
public import ProofAtlas.FPP.Cone
public import ProofAtlas.FPP.Contact

/-!
# Contact with the unit diamond, in inverse coordinates

Contact at a direction is determined solely by the atom at one, with
no gap assumption just above one. The threshold runs continuously and
strictly increasingly from the diagonal to the horizontal axis.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem contact_for_bounded (ν : AdmissibleLaw) {M : ℝ≥0}
    (h : ∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    lawTime ν (diamondPoint s) = 1 ↔ contactThreshold s ≤ ν.val {1} := by
  have hl : HasLaw id ν.val.toMeasure ν.val.toMeasure :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  exact (contact_iff_twoPoint (ν := ν) measurable_id hl hs h).trans (twoPoint_contact_iff hs _)

theorem diamond_contact :
    StrictMonoOn contactThreshold (Icc (0:ℝ) 1) ∧
    LipschitzOnWith 1 contactThreshold (Icc (0:ℝ) 1) ∧
    0 < contactThreshold 0 ∧ contactThreshold 1 = 1 ∧
    ∀ (ν : AdmissibleLaw) (M : ℝ≥0), (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 M) →
      ∀ s ∈ Icc (0:ℝ) 1, lawTime ν (diamondPoint s) = 1 ↔ contactThreshold s ≤ ν.val {1} :=
  ⟨contactThreshold_strict,contactThreshold_lipschitz,contactThreshold_pos ⟨le_rfl,zero_le_one⟩,
    contactThreshold_one,fun ν _ h _ hs => contact_for_bounded ν h hs⟩

end ProofAtlas.FPP.Lattice

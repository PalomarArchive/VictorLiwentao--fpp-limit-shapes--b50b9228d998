module

public import ProofAtlas.FPP.EdgeFunction
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Controlling total variation by quantile disagreement

The supremum over measurable events uses the probability convention. Mathlib's
`tvDist` uses the total mass of the variation measure, twice that supremum.
-/

public section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Exclusion
open Interpolation ProofAtlas.FPP.Lattice

variable {F G : ℝ → ℝ} {a : ℝ}

private theorem event_bound (hf : Bounded F) (hg : Bounded G)
    (h : Rounding.uniform {t | F t ≠ G t} ≤ ENNReal.ofReal a) (ha : 0 ≤ a)
    {S : Set ℝ≥0} (hs : MeasurableSet S) :
    ((edgeLaw F).val : Measure ℝ≥0).real S - ((edgeLaw G).val : Measure ℝ≥0).real S ≤ a := by
  rw [sub_le_iff_le_add, Measure.real, Measure.real, ← hf.law.map_eq, ← hg.law.map_eq,
    Measure.map_apply hf.meas.real_toNNReal hs, Measure.map_apply hg.meas.real_toNNReal hs]
  have sub : (fun t => (F t).toNNReal) ⁻¹' S ⊆
      {t | F t ≠ G t} ∪ (fun t => (G t).toNNReal) ⁻¹' S := by
    intro t ht
    by_cases e : F t = G t
    · right
      change (G t).toNNReal ∈ S
      rw [← e]
      exact ht
    exact Or.inl e
  have hb := ((measure_mono (μ := Rounding.uniform) sub).trans
    (measure_union_le _ _)).trans (add_le_add_left h _)
  have hr := ENNReal.toReal_mono (by finiteness) hb
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal ha] at hr

theorem tv_of_mismatch (hf : Bounded F) (hg : Bounded G)
    (h : Rounding.uniform {t | F t ≠ G t} ≤ ENNReal.ofReal a) (ha : 0 ≤ a) :
    ∀ S : Set ℝ≥0, MeasurableSet S →
      |(↑((edgeLaw F).val S) : ℝ) - ↑((edgeLaw G).val S)| ≤ a := by
  intro S hs
  have rev : Rounding.uniform {t | G t ≠ F t} ≤ ENNReal.ofReal a := by
    convert h using 2
    ext t
    exact ne_comm
  have eq (μ : ProbabilityMeasure ℝ≥0) : (↑(μ S) : ℝ) = (μ : Measure ℝ≥0).real S := by
    rw [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal]
  rw [eq, eq, abs_sub_le_iff]
  exact ⟨event_bound hf hg h ha hs, event_bound hg hf rev ha hs⟩

theorem tvDist_of_mismatch (hf : Bounded F) (hg : Bounded G)
    (h : Rounding.uniform {t | F t ≠ G t} ≤ ENNReal.ofReal a) (ha : 0 ≤ a) :
    tvDist ((edgeLaw F).val : Measure ℝ≥0) ((edgeLaw G).val : Measure ℝ≥0) ≤ 2*a := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition
    ((edgeLaw F).val : Measure ℝ≥0) ((edgeLaw G).val : Measure ℝ≥0)
  have rev : Rounding.uniform {t | G t ≠ F t} ≤ ENNReal.ofReal a := by
    convert h using 2
    ext t
    exact ne_comm
  rw [hs.tvDist_eq, two_mul]
  exact add_le_add (event_bound hg hf rev ha hs.measurableSet)
    (event_bound hf hg h ha hs.measurableSet.compl)

end ProofAtlas.FPP.Exclusion

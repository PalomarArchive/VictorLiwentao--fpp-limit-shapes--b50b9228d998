module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Eliminating the scale in the radial tests

This proves the finite optimization step of §5 by eliminating one scalar.
After using the budget for the error term, every constraint has the form
`y i ≤ w i * c`. Positive slopes impose lower bounds on the scale and
negative slopes impose upper bounds. Testing each lower bound against
each upper bound produces the two-coordinate rational forms of (5.1).
-/

@[expose] public section

namespace ProofAtlas.FPP

open Finset

variable {ι : Type*}

private theorem scale_exists [Fintype ι] (w y : ι → ℝ) (B : ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧ ∀ i, y i ≤ w i * c) ↔
      0 ≤ B ∧
      (∀ i, y i ≤ if 0 < w i then w i * B else 0) ∧
      ∀ i j, 0 < w i → w j < 0 → y i * (-w j) ≤ (-y j) * w i := by
  constructor
  · rintro ⟨c, hc, hcB, h⟩
    refine ⟨hc.trans hcB, fun i => ?_, fun i j hi hj => ?_⟩
    · refine (h i).trans ?_
      split
      · exact mul_le_mul_of_nonneg_left hcB (by assumption : 0 < w i).le
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (by assumption)) hc
    · calc
        _ ≤ w i * c * (-w j) := mul_le_mul_of_nonneg_right (h i) (neg_nonneg.mpr hj.le)
        _ = -(w j * c) * w i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (h j)) hi.le
  · rintro ⟨hB, h, hp⟩
    let lower : Option ι → ℝ
      | none => 0
      | some i => if 0 < w i then y i / w i else 0
    let c := univ.sup' univ_nonempty lower
    have hc : 0 ≤ c := le_sup' lower (mem_univ none)
    refine ⟨c, hc, ?_, fun j => ?_⟩
    · apply sup'_le
      rintro (_ | i) _
      · exact hB
      · change (if 0 < w i then y i / w i else 0) ≤ B
        split
        · rename_i hi
          rw [div_le_iff₀ hi, mul_comm]
          simpa only [ite_eq_left hi] using h i
        · exact hB
    · rcases lt_trichotomy 0 (w j) with hj | hj | hj
      · rw [mul_comm, ← div_le_iff₀ hj]
        have hl : lower (some j) ≤ c := le_sup' lower (mem_univ (some j))
        simpa only [lower, ite_eq_left hj] using hl
      · simpa only [← hj, zero_mul, lt_self_iff_false, ite_false] using h j
      · have hy : y j ≤ 0 := by simpa only [ite_eq_right hj.not_gt] using h j
        have ha : c ≤ (-y j) / (-w j) := by
          have hz := div_nonneg (neg_nonneg.mpr hy) (neg_nonneg.mpr hj.le)
          apply sup'_le
          rintro (_ | i) _
          · exact hz
          · change (if 0 < w i then y i / w i else 0) ≤ _
            split
            · rename_i hi
              exact (div_le_div_iff₀ hi (neg_pos.mpr hj)).mpr (hp i j hi hj)
            · exact hz
        rw [le_div_iff₀ (neg_pos.mpr hj)] at ha
        linarith only [ha]

/-- A one-coordinate vertex weight, using `w = n*d - 1` for signed slope `d`. -/
def single (n w : ℚ) : ℚ := if 0 < w then n / (w + 1) else n

/-- The two positive weights where both dual constraints are active.
Invalid pairs contribute the origin. -/
def pair (n w v : ℚ) : ℚ × ℚ :=
  if 0 < w ∧ v < 0 then (n * (-v) / (w - v), n * w / (w - v)) else (0, 0)

private theorem single_le (n w : ℚ) (x B : ℝ) :
    (single n w : ℝ) * x ≤ B ↔
    (n : ℝ) * x - B ≤ if 0 < (w : ℝ) then (w : ℝ) * B else 0 := by
  unfold single
  by_cases h : 0 < w
  · have hw : 0 < (w : ℝ) := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left hw, Rat.cast_div, Rat.cast_add, Rat.cast_one, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : (0 : ℝ) < w + 1)]
    constructor <;> intro ha <;> linarith only [ha]
  · have hw : ¬ 0 < (w : ℝ) := by exact_mod_cast h
    rw [ite_eq_right h, ite_eq_right hw, sub_nonpos]

private theorem pair_le (n w v : ℚ) (x y B : ℝ) (hB : 0 ≤ B) :
    ((pair n w v).1 : ℝ) * x + ((pair n w v).2 : ℝ) * y ≤ B ↔
      0 < (w : ℝ) → (v : ℝ) < 0 →
        ((n : ℝ) * x - B) * (-(v : ℝ)) ≤ -((n : ℝ) * y - B) * (w : ℝ) := by
  unfold pair
  by_cases h : 0 < w ∧ v < 0
  · have hw : 0 < (w : ℝ) := by exact_mod_cast h.1
    have hv : (v : ℝ) < 0 := by exact_mod_cast h.2
    simp only [ite_eq_left h, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_sub,
      div_mul_eq_mul_div, ← add_div, div_le_iff₀ (sub_pos.mpr (hv.trans hw))]
    constructor
    · intro ha _ _
      linarith only [ha]
    · intro ha
      linarith only [ha hw hv]
  · simp only [ite_eq_right h, Rat.cast_zero, zero_mul, add_zero]
    exact iff_of_true hB (fun hw hv => False.elim (h (by exact_mod_cast And.intro hw hv)))

/-- Sparse linear forms on the signed coordinates. The index selects
the origin, one axis, or a pair. All weights are determined before
any real measurements `g` are supplied. -/
noncomputable def sparseForm (n : ℚ) (w : ι → ℚ) (g : ι → ℝ) :
    Option (ι × Option ι) → ℝ
  | none => 0
  | some (i, none) => (single n (w i) : ℝ) * g i
  | some (i, some j) =>
    ((pair n (w i) (w j)).1 : ℝ) * g i + ((pair n (w i) (w j)).2 : ℝ) * g j

/-- Maximum of the sparse forms for this row. -/
noncomputable def sparseValue [Fintype ι] (n : ℚ) (w : ι → ℚ) (g : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty (sparseForm n w g)

/-- Fourier–Motzkin elimination for the signed scale constraints. -/
theorem sparseValue_le_iff [Fintype ι] (n : ℚ) (w : ι → ℚ) (g : ι → ℝ) (B : ℝ) :
    sparseValue n w g ≤ B ↔
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧ ∀ i, (n : ℝ) * g i - B ≤ (w i : ℝ) * c := by
  rw [sparseValue, sup'_le_iff, scale_exists (fun i => (w i : ℝ)) (fun i => (n : ℝ) * g i - B)]
  constructor
  · intro h
    have hB : 0 ≤ B := h none (mem_univ _)
    refine ⟨hB, fun i => ?_, fun i j => ?_⟩
    · exact (single_le n (w i) (g i) B).mp (h (some (i, none)) (mem_univ _))
    · exact (pair_le n (w i) (w j) (g i) (g j) B hB).mp (h (some (i, some j)) (mem_univ _))
  · rintro ⟨hB, hs, hp⟩ (_ | ⟨i, _ | j⟩) _
    · exact hB
    · exact (single_le n (w i) (g i) B).mpr (hs i)
    · exact (pair_le n (w i) (w j) (g i) (g j) B hB).mpr (hp i j)

end ProofAtlas.FPP

module

public import ProofAtlas.FPP.Sparse

/-!
# The value of a finite radial test

The rational interval endpoints need no regularity and may coincide.
This file proves (5.2), attainment of the minimum and the pointwise
error bound (5.4). No general linear programming duality is required.
-/

@[expose] public section

namespace ProofAtlas.FPP

open Finset

variable {V : Type*}

/-- The excess over the two interval endpoints, truncated at zero. -/
noncomputable def intervalError (a b x : ℝ) : ℝ := max 0 (max (x - b) (a - x))

/-- For ordered endpoints, the excess is the distance to the closed interval. -/
theorem intervalError_isLeast {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    IsLeast ((fun y => |x - y|) '' Set.Icc a b) (intervalError a b x) := by
  have hmin : ∀ y ∈ Set.Icc a b, intervalError a b x ≤ |x - y| := by
    rintro y ⟨hay, hyb⟩
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (sub_le_sub_left hyb x).trans (le_abs_self _)
    · exact (sub_le_sub_right hay x).trans (by rw [← abs_sub_comm]; exact le_abs_self _)
  refine ⟨?_, ?_⟩
  · rcases le_total x a with h | h
    · refine ⟨a, ⟨le_rfl, hab⟩, le_antisymm ?_ (hmin a ⟨le_rfl, hab⟩)⟩
      change |x - a| ≤ _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_max_of_le_right (le_max_right _ _)
    rcases le_total b x with h' | h'
    · refine ⟨b, ⟨hab, le_rfl⟩, le_antisymm ?_ (hmin b ⟨hab, le_rfl⟩)⟩
      change |x - b| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      exact le_max_of_le_right (le_max_left _ _)
    · refine ⟨x, ⟨h, h'⟩, le_antisymm ?_ (hmin x ⟨h, h'⟩)⟩
      change |x - x| ≤ _
      rw [sub_self, abs_zero]
      exact le_max_left _ _
  · rintro _ ⟨y, hy, rfl⟩
    exact hmin y hy

variable [Fintype V]

/-- Signed coordinates correspond to the `a` and `b` variables of (5.1). -/
noncomputable def rowValue (n : ℚ) (L U : V → ℚ) (g : V → ℝ) : ℝ :=
  sparseValue n (fun i : Bool × V => n * (if i.1 then U i.2 else -L i.2) - 1)
    (fun i => if i.1 then g i.2 else -g i.2)

/-- For budget `B` and scale `c` the remaining pointwise error is `(B-c)/n`. -/
theorem rowValue_le_iff {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) (B : ℝ) :
    rowValue n L U g ≤ B ↔
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧
        ∀ v, intervalError (c * L v) (c * U v) (g v) ≤ (B - c) / n := by
  have hnr : 0 < (n : ℝ) := Rat.cast_pos.mpr hn
  rw [rowValue, sparseValue_le_iff]
  constructor
  · rintro ⟨c, hc, hcB, h⟩
    refine ⟨c, hc, hcB, fun v => ?_⟩
    have hu := h (true, v)
    have hl := h (false, v)
    simp only [Bool.false_eq_true, ite_true, ite_false, Rat.cast_neg, Rat.cast_one,
      Rat.cast_mul, Rat.cast_sub] at hu hl
    refine max_le (div_nonneg (sub_nonneg.mpr hcB) hnr.le) (max_le ?_ ?_)
    · rw [le_div_iff₀ hnr]
      linarith only [hu]
    · rw [le_div_iff₀ hnr]
      linarith only [hl]
  · rintro ⟨c, hc, hcB, h⟩
    refine ⟨c, hc, hcB, ?_⟩
    rintro ⟨s, v⟩
    obtain ⟨hu, hl⟩ := max_le_iff.mp (max_le_iff.mp (h v)).2
    rw [le_div_iff₀ hnr] at hu hl
    cases s <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, Rat.cast_neg, Rat.cast_one,
        Rat.cast_mul, Rat.cast_sub] <;>
      linarith only [hl, hu]

theorem rowValue_nonneg {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) :
    0 ≤ rowValue n L U g := by
  obtain ⟨_, hc, hcB, _⟩ := (rowValue_le_iff hn L U g _).mp le_rfl
  exact hc.trans hcB

/-- A scale with exact simultaneous coverage gives an upper bound, as in (5.3). -/
theorem rowValue_le_of_cover {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, c * L v ≤ g v ∧ g v ≤ c * U v) :
    rowValue n L U g ≤ c := by
  refine (rowValue_le_iff hn L U g c).mpr ⟨c, hc, le_rfl, fun v => ?_⟩
  rw [sub_self, zero_div]
  exact max_le le_rfl (max_le (sub_nonpos.mpr (h v).2) (sub_nonpos.mpr (h v).1))

/-- The pointwise estimate of (5.4), retaining the tighter term `(B-c)/n`. -/
theorem rowValue_error {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g μ : V → ℝ)
    {η B : ℝ} (hμ : ∀ v, (L v : ℝ) ≤ μ v ∧ μ v ≤ U v)
    (hwidth : ∀ v, (U v : ℝ) - L v ≤ η) (hB : rowValue n L U g ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧
      ∀ v, |g v - c * μ v| ≤ (B - c) / n + c * η := by
  obtain ⟨c, hc, hcB, h⟩ := (rowValue_le_iff hn L U g B).mp hB
  refine ⟨c, hc, hcB, fun v => abs_le.mpr ?_⟩
  obtain ⟨hu, hl⟩ := max_le_iff.mp (max_le_iff.mp (h v)).2
  have hw := mul_le_mul_of_nonneg_left (hwidth v) hc
  have hlo := mul_le_mul_of_nonneg_left (hμ v).1 hc
  have hhi := mul_le_mul_of_nonneg_left (hμ v).2 hc
  constructor <;> linarith only [hu, hl, hw, hlo, hhi]

variable [Nonempty V]

/-- Primal cost at a given scale as in (5.2). -/
noncomputable def scaleCost (n : ℚ) (L U : V → ℚ) (g : V → ℝ) (c : ℝ) : ℝ :=
  c + (n : ℝ) * univ.sup' univ_nonempty
    (fun v => intervalError (c * L v) (c * U v) (g v))

private theorem cost_le_iff {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) (c B : ℝ) :
    scaleCost n L U g c ≤ B ↔
      c ≤ B ∧ ∀ v, intervalError (c * L v) (c * U v) (g v) ≤ (B - c) / n := by
  have hnr : 0 < (n : ℝ) := Rat.cast_pos.mpr hn
  rw [scaleCost, add_comm, ← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ hnr, sup'_le_iff]
  constructor
  · intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have h0 : (0 : ℝ) ≤ (B - c) / n := (le_max_left _ _).trans (h v (mem_univ _))
    rw [le_div_iff₀ hnr, zero_mul, sub_nonneg] at h0
    exact ⟨h0, fun i => h i (mem_univ _)⟩
  · exact fun h v _ => h.2 v

/-- Lemma 5.1. The maximum of the rational sparse forms is the **attained**
minimum of the primal costs over all real nonnegative scales. -/
theorem rowValue_isLeast {n : ℚ} (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) :
    IsLeast (scaleCost n L U g '' Set.Ici 0) (rowValue n L U g) := by
  have lower : ∀ c : ℝ, 0 ≤ c → rowValue n L U g ≤ scaleCost n L U g c :=
    fun c hc => (rowValue_le_iff hn L U g _).mpr
      ⟨c, hc, (cost_le_iff hn L U g c _).mp le_rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, h⟩ := (rowValue_le_iff hn L U g _).mp le_rfl
    exact ⟨c, hc, le_antisymm ((cost_le_iff hn L U g c _).mpr h) (lower c hc)⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact lower c hc

end ProofAtlas.FPP

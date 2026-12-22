module

public import ProofAtlas.FPP.Rational
public import ProofAtlas.FPP.Uniform
public import ProofAtlas.FPP.Scaling

/-!
# The exact rational tables of Sections 2–5

Index k denotes manuscript level n = k + 1. The maximum-width error
includes the two Lipschitz corrections for moving to a grid point.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

abbrev TableRow (k : ℕ) := {π : normalizedLaws // Rounding.IsRow (k+1) π}

instance rowFintype (k : ℕ) : Fintype (TableRow k) := (Rounding.rows_finite (Nat.succ_pos k)).fintype

theorem rows_nonempty (k : ℕ) : Nonempty (TableRow k) := by
  let ν : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 0, inferInstance⟩
  have h : scale ν 0 ∈ normalizedLaws := by
    change momentSq (scale ν 0) ≤ 1
    simp [momentSq_scale]
  exact ⟨Rounding.chosen ⟨_,h⟩ (Nat.succ_pos k),
    Rounding.chosen_isRow _ _⟩

abbrev table (k : ℕ) : Test Direction where
  V := Grid (k+1)
  R := TableRow k
  finV := inferInstance
  finR := rowFintype k
  nonempty := rows_nonempty k
  point := direction (Nat.succ_pos k)
  lo π p := (lower_rational π.val (Nat.succ_pos k) p).choose
  hi π p := (Rounding.upper_rational (Nat.succ_pos k) π.property p).choose

theorem table_lo (k : ℕ) (π : TableRow k) (p : Grid (k+1)) :
    ((table k).lo π p : ℝ) = lower π.val (direction (Nat.succ_pos k) p) (k+1) :=
  (lower_rational π.val (Nat.succ_pos k) p).choose_spec

theorem table_hi (k : ℕ) (π : TableRow k) (p : Grid (k+1)) :
    ((table k).hi π p : ℝ) = upper π.val (direction (Nat.succ_pos k) p) (k+1) :=
  (Rounding.upper_rational (Nat.succ_pos k) π.property p).choose_spec

def eastDirection : Direction := ⟨(1,0), by simp [Prod.norm_def]⟩

theorem table_indices_nonempty (k : ℕ) :
    (univ : Finset ((table k).R × (table k).V)).Nonempty :=
  ⟨(Classical.choice (table k).nonempty, snap (k+1) eastDirection), mem_univ _⟩

def width (k : ℕ) : ℚ :=
  univ.sup' (table_indices_nonempty k)
    (fun p => (table k).hi p.1 p.2 - (table k).lo p.1 p.2)

theorem width_attained (k : ℕ) :
    ∃ (π : TableRow k) (p : Grid (k+1)),
      (width k : ℝ) = upper π.val (direction (Nat.succ_pos k) p) (k+1) -
        lower π.val (direction (Nat.succ_pos k) p) (k+1) := by
  obtain ⟨⟨π, p⟩, _, h⟩ := exists_mem_eq_sup' (table_indices_nonempty k)
    (fun p => (table k).hi p.1 p.2 - (table k).lo p.1 p.2)
  refine ⟨π, p, ?_⟩
  rw [width, h, Rat.cast_sub, table_hi, table_lo]

theorem width_tendsto : Tendsto (fun k => (width k : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun k => by
      obtain ⟨π,p,h⟩ := width_attained k
      rw [h]
      exact hb.trans_le (gap_nonneg _ _ _)
  · intro b hb
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (uniform_gap hb)] with k hk
    obtain ⟨π,p,h⟩ := width_attained k
    rw [h]
    exact hk _ _

def eta (k : ℕ) : ℚ := 2*1458/((k+1 : ℕ) : ℚ) + width k

theorem eta_tendsto : Tendsto (fun k => (eta k : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => (↑(k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [eta] using ((tendsto_const_nhds (x := (2*1458 : ℝ))).div_atTop hn).add width_tendsto

theorem table_width (k : ℕ) (π : (table k).R) (p : (table k).V) :
    ((table k).hi π p : ℝ) - (table k).lo π p ≤ width k := by
  rw [← Rat.cast_sub, Rat.cast_le, width]
  exact le_sup' (s := univ) (fun r : (table k).R × (table k).V => (table k).hi r.1 r.2 - (table k).lo r.1 r.2) (mem_univ (π,p))

theorem gap_le_eta (k : ℕ) (π : TableRow k) (x : Direction) :
    upper π.val x (k+1) - lower π.val x (k+1) ≤ eta k := by
  let y := direction (Nat.succ_pos k) (snap (k+1) x)
  have hs : dist y.val x.val ≤ 1 / (↑(k+1 : ℕ) : ℝ) := snap_error _ _
  have h := table_width k π (snap (k+1) x)
  rw [table_hi, table_lo] at h
  have hu := upper_sub_le π.val x y (k+1)
  rw [dist_comm] at hu
  simp only [eta, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith [lower_sub_le π.val y x (k+1)]

/-- The hypotheses of the compact inversion argument hold for the actual
i.i.d. laws, finite graphs, and strict crossing certificates. -/
theorem table_covers : Covers table profile (fun k => (eta k : ℝ)) where
  cover k ν := by
    obtain ⟨π,hπ,h⟩ := Rounding.exists_covering_row ν (Nat.succ_pos k)
    refine ⟨(⟨π,hπ⟩ : TableRow k), fun p => ?_⟩
    rw [table_lo, table_hi]
    exact ⟨(lower_le_planeTime _ _ _).trans (h _).1, (h _).2⟩
  witness k := by
    intro (π : TableRow k)
    refine ⟨π.val, fun p => ?_⟩
    rw [table_lo, table_hi]
    exact ⟨lower_le_planeTime _ _ _, planeTime_le_upper _ _ _⟩
  width k π p := by
    refine (table_width _ _ _).trans ?_
    rw [eta, Rat.cast_add]
    exact le_add_of_nonneg_left (by positivity)
  gap := eta_tendsto
  grid x := ⟨fun k => snap (k+1) x, tendsto_snap x⟩

end ProofAtlas.FPP.Lattice

module

public import Mathlib.Data.Rat.Floor
public import ProofAtlas.FPP.Computed

/-!
# Executable evaluation of a row in rational directions

Round the rational direction down on the square mesh. The upper table
entry differs from the original time constant by at most the computable
uniform error of the level, including the directional rounding.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open Rounding

theorem rat_floor (n : ℕ) (x : ℚ) : ⌊(n:ℚ)*x⌋ = ⌊(n:ℝ)*x⌋ := by
  rw [← Rat.floor_cast (α:=ℝ)]
  simp only [Rat.cast_mul,Rat.cast_natCast]

noncomputable def sampleDir (x : ℚ × ℚ) (hx : max |x.1| |x.2| = 1) : Direction :=
  ⟨((x.1:ℝ),(x.2:ℝ)), by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    dsimp
    exact_mod_cast hx⟩

def ratSnap (n : ℕ) (x : ℚ × ℚ) (hx : max |x.1| |x.2| = 1) : Grid n := by
  refine ⟨(⟨⌊(n:ℚ)*x.1⌋,?_⟩,⟨⌊(n:ℚ)*x.2⌋,?_⟩),?_⟩
  · rw [rat_floor]
    exact (snap n (sampleDir x hx)).val.1.property
  · rw [rat_floor]
    exact (snap n (sampleDir x hx)).val.2.property
  · simp only [rat_floor]
    exact (snap n (sampleDir x hx)).property

private theorem ratSnap_eq (n : ℕ) (x : ℚ × ℚ) (hx : max |x.1| |x.2| = 1) :
    ratSnap n x hx = snap n (sampleDir x hx) := by
  exact Subtype.ext (Prod.ext (Subtype.ext (rat_floor _ _)) (Subtype.ext (rat_floor _ _)))

def rationalEval {n : ℕ} (c : Counts n) (x : ℚ × ℚ) : ℚ :=
  if hx : max |x.1| |x.2| = 1 then upperRat c (ratSnap n x hx) else 0

theorem rationalEval_error_bracket {n : ℕ} (hn : 0 < n) (c : {c // c ∈ enumerate n})
    {x : ℚ × ℚ} (hx : max |x.1| |x.2| = 1)
    {ν : normalizedLaws} (h : ∀ y : Direction, planeTime (decode hn c) y.val ≤ planeTime ν y.val ∧
      planeTime ν y.val ≤ upper (decode hn c) y n) :
    |(rationalEval c.val x : ℝ) - planeTime ν ((x.1:ℝ),(x.2:ℝ))| ≤
      errorRat (n-1) := by
  cases n with
  | zero => omega
  | succ k =>
    let z := sampleDir x hx
    let p := snap (k+1) z
    let y := direction hn p
    let ρ := decode hn c
    have hgap := table_width k ⟨ρ,decode_isRow hn c⟩ p
    rw [table_hi,table_lo] at hgap
    change upper ρ y (k+1) - lower ρ y (k+1) ≤ (width k:ℝ) at hgap
    have hdist : dist y.val z.val ≤ 1 / (↑(k+1:ℕ):ℝ) := snap_error hn z
    have ht := (planeTime_lipschitz ν y.val z.val).trans
      (mul_le_mul_of_nonneg_left hdist (by norm_num))
    rw [rationalEval,dite_eq_left hx,ratSnap_eq,upperRat_eq hn c,Nat.add_sub_cancel,errorRat_eq]
    change |upper ρ y (k+1) - planeTime ν z.val| ≤ (eta k:ℝ)
    simp only [eta, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    have hu : planeTime ν y.val ≤ upper ρ y (k+1) := (h y).2
    have hl := (lower_le_planeTime ρ y (k+1)).trans (h y).1
    have hp : 0 ≤ 1 / (↑(k+1:ℕ):ℝ) := by positivity
    rw [abs_le] at ht ⊢
    simp only [div_eq_mul_inv] at hp ht ⊢
    constructor <;> linarith

theorem rationalEval_error {n : ℕ} (hn : 0 < n) (c : {c // c ∈ enumerate n})
    {x : ℚ × ℚ} (hx : max |x.1| |x.2| = 1) :
    |(rationalEval c.val x : ℝ) - planeTime (decode hn c) ((x.1:ℝ),(x.2:ℝ))| ≤
      errorRat (n-1) :=
  rationalEval_error_bracket hn c hx fun y => ⟨le_rfl,planeTime_le_upper _ y _⟩

end ProofAtlas.FPP.Lattice

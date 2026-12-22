module

public import ProofAtlas.FPP.Dyadic
public import ProofAtlas.FPP.RowTail

/-!
# Uniform oscillation over dyadic lattice squares

At each scale there is one long vertical route, a pair of horizontal
routes for each row and one fixed-length connector for each endpoint.
The probability bound is uniform in the choice of anchor.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Finset MeasureTheory Filter
open scoped NNReal ENNReal

def badRows (n : ℕ) (u : Vertex) : Set Environment :=
  ⋃ j ∈ range n, expensive n (u+j • up) east ∩ expensive n (u+j • up+offset) east

def badLinks (n : ℕ) (u : Vertex) : Set Environment :=
  ⋃ p ∈ range n ×ˢ range n, connEvent n (site u p.1 p.2)

def badSquare (n : ℕ) (u : Vertex) :=
  (expensive (2*n) u up ∪ badRows n u) ∪ badLinks n u

theorem badRows_le (ν : normalizedLaws) {n : ℕ} (hn : 0 < n) (u : Vertex) :
    field ν.val (badRows n u) ≤ 10000 / (n : ℝ≥0∞) := by
  refine (measure_biUnion_finset_le (range n) _).trans ?_
  refine (sum_le_card_nsmul _ _ ((100/(n:ℝ≥0∞))*(100/n)) ?_).trans ?_
  · intro j _
    rw [corridors_independent]
    exact mul_le_mul' (row_tail ν (d := east) rfl _ hn) (row_tail ν (d := east) rfl _ hn)
  rw [card_range, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_div_cancel (by positivity) (by simp),
    ← mul_div_assoc]
  norm_num

theorem badLinks_le (ν : normalizedLaws) (n : ℕ) (u : Vertex) :
    field ν.val (badLinks n u) ≤ (n:ℝ≥0∞)^2 * connProb ν n := by
  refine (measure_biUnion_finset_le (range n ×ˢ range n) _).trans ?_
  simp only [conn_measure, sum_const, card_product, card_range, nsmul_eq_mul,
    Nat.cast_mul, sq, le_refl]

theorem badSquare_le (ν : normalizedLaws) {n : ℕ} (hn : 0 < n) (u : Vertex) :
    field ν.val (badSquare n u) ≤ 10100 / (n:ℝ≥0∞) + (n:ℝ≥0∞)^2 * connProb ν n := by
  refine (measure_union_le _ _).trans (add_le_add ?_ (badLinks_le ν n u))
  have he : (10100:ℝ≥0∞) / n = 100/n + 10000/n := by rw [← ENNReal.add_div]; norm_num
  rw [he]
  refine (measure_union_le _ _).trans (add_le_add ?_ (badRows_le ν hn u))
  refine (row_tail ν (d := up) rfl u (show 0 < 2*n by omega)).trans ?_
  exact ENNReal.div_le_div_left (by exact_mod_cast (show n ≤ 2*n by omega)) _

theorem square_ae (ν : normalizedLaws) (anchor : ℕ → Vertex) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i < 2^k → j < 2^k →
      |travel (site (anchor k) i j) w - travel (anchor k) w| ≤ 10000 * ((2^k:ℕ) : ℝ) := by
  have hfinite : (∑' k : ℕ, field ν.val (badSquare (2^k) (anchor k))) ≠ ∞ := by
    have h (k : ℕ) : field ν.val (badSquare (2^k) (anchor k)) ≤
        10100 * ((2:ℝ≥0∞)⁻¹)^k + 4^k * connProb ν (2^k) := by
      apply (badSquare_le ν (by positivity) _).trans_eq
      rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow, ← pow_mul,
        Nat.mul_comm, pow_mul]
      norm_num
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ?_, conn_sum ν⟩
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num : (2:ℝ≥0∞)⁻¹ < 1)).ne'
  filter_upwards [ae_eventually_notMem hfinite] with w hw
  filter_upwards [hw, eventually_ge_atTop 3] with k hk hk'
  intro i j hi hj
  have hn : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk'
  simp only [badSquare, badRows, badLinks, Set.mem_union, Set.mem_iUnion, not_or,
    not_exists, mem_range] at hk
  exact square_bound hn hi hj hk.1.1 (hk.1.2 j hj) (le_of_not_gt
    (hk.2 (i,j) (mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩)))

end ProofAtlas.FPP.Lattice

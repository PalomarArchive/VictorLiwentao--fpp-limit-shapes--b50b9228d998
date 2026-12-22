module

public import ProofAtlas.FPP.Square
public import ProofAtlas.FPP.RayAlmostSure
public import ProofAtlas.FPP.AlmostLower
public import ProofAtlas.FPP.ShapeScaling

/-!
# The almost sure uniform passage-time approximation

For each fixed precision we use finitely many anchor rays. In the annulus
with radii between M·2^k and 2M·2^k we tile by squares of side 2^k and
compare to the lower left corner. The shape bound is simultaneous in
all lattice vertices, including those between the chosen rays.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Filter Set
open scoped NNReal ENNReal

def anchors (M : ℕ) : Finset Vertex :=
  Finset.Icc (-(2*(M:ℤ))) (2*(M:ℤ)) ×ˢ Finset.Icc (-(2*(M:ℤ))) (2*(M:ℤ))

theorem anchor_coord {M n : ℕ} (hn : 0 < n) {x : ℤ} (hx : x.natAbs < 2*M*n) :
    ∃ (a : ℤ) (i : ℕ), -(2*(M:ℤ)) ≤ a ∧ a ≤ 2*M ∧ i < n ∧ x = n*a + (i : ℤ) := by
  have hn' : 0 < (n:ℤ) := by omega
  have h : (-(2*(M:ℤ))) * n < x ∧ x < (2*(M:ℤ))*n := by
    rw [neg_mul]
    have hx' : x.natAbs < (↑(2*M*n : ℕ) : ℤ) := by exact_mod_cast hx
    push_cast at hx'
    exact abs_lt.mp hx'
  refine ⟨x / n, (x % (n:ℤ)).toNat, (Int.le_ediv_iff_mul_le hn').mpr h.1.le,
    ((Int.ediv_lt_iff_lt_mul hn').mpr h.2).le, ?_, ?_⟩
  · have := Int.emod_lt_of_pos x hn'
    omega
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
  rw [add_comm]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem dyadic_tile {M n : ℕ} (hn : 0 < n) (z : Vertex) (hz : radius z < 2*M*n) :
    ∃ a ∈ anchors M, ∃ i j : ℕ, i < n ∧ j < n ∧ z = site (n • a) i j := by
  obtain ⟨a,i,h₁,h₂,hi,hx⟩ := anchor_coord hn ((max_lt_iff.mp hz).1)
  obtain ⟨b,j,h₃,h₄,hj,hy⟩ := anchor_coord hn ((max_lt_iff.mp hz).2)
  refine ⟨(a,b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂⟩,
    Finset.mem_Icc.mpr ⟨h₃,h₄⟩⟩, i, j, hi, hj, ?_⟩
  ext <;> simp [site, up, east, hx, hy]

theorem tile_distance (u : Vertex) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    dist (point u) (point (site u i j)) ≤ n := by
  rw [point_dist]
  apply Nat.cast_le.mpr
  simp [radius, site, up, east]
  omega

theorem dyadic_annulus {M R k : ℕ} (hM : 0 < M) (h : M * 2^k ≤ R) :
    ∃ l : ℕ, k ≤ l ∧ M*2^l ≤ R ∧ R < 2*M*2^l := by
  have hk : 2^k ≤ R/M := (Nat.le_div_iff_mul_le hM).mpr (by rwa [Nat.mul_comm])
  obtain ⟨l, hl, hu⟩ := exists_nat_pow_near
    ((show 1 ≤ 2^k from Nat.one_le_two_pow).trans hk) (by decide : 1 < (2:ℕ))
  have hkl : k < l+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hk.trans_lt hu)
  refine ⟨l, by omega, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp hl
  have := (Nat.div_lt_iff_lt_mul hM).mp hu
  rw [pow_succ] at this
  exact this.trans_eq (by ring)

theorem ae_anchor_upper (ν : normalizedLaws) (a : Vertex) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i < 2^k → j < 2^k →
      travel (site ((2^k:ℕ) • a) i j) w ≤
        planeTime ν (point (site ((2^k:ℕ) • a) i j)) + 11459 * ((2^k:ℕ):ℝ) := by
  filter_upwards [square_ae ν (fun k => (2^k:ℕ) • a), ae_ray_upper ν a 1 one_pos] with w hw hr
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hw, ht.eventually hr] with k hs htv
  intro i j hi hj
  have hosc := (abs_le.mp (hs i j hi hj)).2
  have hdist := tile_distance ((2^k:ℕ) • a) hi hj
  have hp := planeTime_sub_le ν (point ((2^k:ℕ) • a)) (point (site ((2^k:ℕ) • a) i j))
  rw [point_nsmul, planeTime_natCast_smul, planeTime_point] at hp
  rw [point_nsmul] at hdist
  linarith only [hosc, hdist, hp, htv]

theorem ae_upper_all (ν : normalizedLaws) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ R : ℕ in atTop, ∀ z : Vertex, R ≤ radius z →
      travel z w ≤ planeTime ν (point z) + ε * (radius z : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (11459 / ε)
  have hm : 0 < M := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : (0:ℝ) < 11459/ε).trans hM)
  have he := (div_lt_iff₀ hε).mp hM
  filter_upwards [ae_all_iff.mpr (ae_anchor_upper ν)] with w hw
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_all_finset (anchors M)).mpr fun a _ => hw a)
  filter_upwards [eventually_ge_atTop (M * 2^k)] with R hR
  intro z hz
  obtain ⟨l,hl,lo,hi⟩ := dyadic_annulus hm (hR.trans hz)
  obtain ⟨a,ha,i,j,hi',hj',eq⟩ := dyadic_tile (by positivity) z hi
  have hu := hk l hl a ha i j hi' hj'
  rw [← eq] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  have hh : (M:ℝ) * ((2^l:ℕ) : ℝ) ≤ radius z := by exact_mod_cast lo
  exact (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg _)).trans
    (by rw [mul_comm (M:ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hh hε.le)

theorem normalized_limit : NormalizedLimit := by
  intro ν ε hε
  filter_upwards [ae_lower_all ν ε hε, ae_upper_all ν ε hε] with w hl hu
  filter_upwards [hl, hu] with R h₁ h₂
  intro z hz
  exact abs_sub_le_iff.mpr ⟨by linarith [h₂ z hz], by linarith [h₁ z hz]⟩

end ProofAtlas.FPP.Lattice

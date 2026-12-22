module

public import ProofAtlas.FPP.Strip

/-!
# A finite cover of the grid lines

Subdivide each tile edge into M segments of length n. The short segment
events cost O(1/M²) each. Only O(M) of these are needed for fixed H.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open Finset MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- Indices used for grid lines in a symmetric window. -/
def indices (B : ℕ) : Finset ℤ := Ico (-(B : ℤ)) (B : ℤ)

/-- The first component scales by n to an anchor, the second is a unit step. -/
def strips (H M : ℕ) : Finset (Vertex × Vertex) :=
  let S := indices (H+1) ×ˢ indices ((H+1)*M)
  (S.image fun p => ((p.1*M, p.2), (0,1))) ∪ (S.image fun p => ((p.2, p.1*M), (1,0)))

theorem card_indices (B : ℕ) : (indices B).card = 2*B := by
  rw [indices, Int.card_Ico]
  omega

theorem strips_count (H M : ℕ) :
    (strips H M).card ≤ 8*(H+1)^2*M := by
  unfold strips
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_product, card_indices, card_indices]
  exact le_of_eq (by ring)

theorem strips_unit {H M : ℕ} {p : Vertex × Vertex} (hp : p ∈ strips H M) :
    radius p.2 = 1 := by
  rcases mem_union.mp hp with h | h <;> obtain ⟨_, _, rfl⟩ := mem_image.mp h <;> rfl

variable {H M n : ℕ}

private theorem window_bounds (hM : 0 < M) (hn : 0 < n) {u : ℤ}
    (hu : window H (M*n) 0 u) :
    u / (↑(M*n : ℕ) : ℤ) ∈ indices (H+1) ∧ u / n ∈ indices ((H+1)*M) := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hm' : 0 < (↑(M*n : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM hn
  rw [indices, indices, mem_Ico, mem_Ico, Int.le_ediv_iff_mul_le hm',
    Int.ediv_lt_iff_lt_mul hm', Int.le_ediv_iff_mul_le hn', Int.ediv_lt_iff_lt_mul hn']
  simp only [window, zero_add, zero_mul, one_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    at hu hm' ⊢
  constructor <;> constructor <;> linarith only [hu.1, hu.2, hm']

private theorem strip_coords (hM : 0 < M) (hn : 0 < n) {u v : ℤ}
    (hu : window H (M*n) 0 u) (hv : window H (M*n) 0 v)
    (hd : (↑(M*n : ℕ) : ℤ) ∣ u) :
    ∃ i ∈ indices (H+1), ∃ b ∈ indices ((H+1)*M), ∃ j : ℕ, j < n ∧
        u = n * (i * (M : ℤ)) ∧ v = n*b + (j : ℤ) := by
  have hn' : 0 < (n : ℤ) := by omega
  refine ⟨_, (window_bounds hM hn hu).1, _, (window_bounds hM hn hv).2,
    (v % (n : ℤ)).toNat, ?_, ?_, ?_⟩
  · have := Int.emod_lt_of_pos v hn'
    omega
  · have h := Int.ediv_mul_cancel hd
    rw [Nat.cast_mul] at h ⊢
    linear_combination -h
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'), add_comm]
    exact (Int.emod_add_mul_ediv _ _).symm

/-- Every relevant grid point is less than n steps from a listed anchor. -/
theorem strips_cover (hM : 0 < M) (hn : 0 < n) {g : Vertex} (hg : g ∈ enlarged H (M*n) 0)
    (hgrid : OnGrid (M*n) g) :
    ∃ p ∈ strips H M, ∃ j ≤ n, g = n • p.1 + j • p.2 := by
  rcases hgrid with h | h
  · obtain ⟨i, hi, b, hb, j, hj, h₁, h₂⟩ := strip_coords hM hn hg.1 hg.2 h
    refine ⟨_, mem_union.mpr (.inl <| mem_image.mpr ⟨(i,b), mem_product.mpr ⟨hi,hb⟩, rfl⟩),
      j, hj.le, ?_⟩
    exact Prod.ext (by simpa [nsmul_eq_mul] using h₁) (by simpa [nsmul_eq_mul] using h₂)
  · obtain ⟨i, hi, b, hb, j, hj, h₂, h₁⟩ := strip_coords hM hn hg.2 hg.1 h
    refine ⟨_, mem_union.mpr (.inr <| mem_image.mpr ⟨(i,b), mem_product.mpr ⟨hi,hb⟩, rfl⟩),
      j, hj.le, ?_⟩
    exact Prod.ext (by simpa [nsmul_eq_mul] using h₁) (by simpa [nsmul_eq_mul] using h₂)

/-- Deviation at the anchor or excessive variation between adjacent anchors. -/
def stripFailure (ν : normalizedLaws) (ε : ℝ) (n : ℕ) (p : Vertex × Vertex) :
    Set (Bond → ℝ≥0) :=
  {w | ε < |(passageTime (n • p.1) w : ℝ) / n - timeConstant ν p.1|} ∪
  {w | ε * n < stripCost n (n • p.1) p.2 w}

theorem strip_ok (ν : normalizedLaws) (hn : 0 < n) {p : Vertex × Vertex} (hp : radius p.2 = 1)
    {ε : ℝ} (hε : 1458 ≤ ε) {w : Bond → ℝ≥0} (h : w ∉ stripFailure ν ε n p)
    {j : ℕ} (hj : j ≤ n) :
    |(passageTime (n • p.1 + j • p.2) w : ℝ) - timeConstant ν (n • p.1 + j • p.2)| ≤
      3 * ε * n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [stripFailure, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
  have ha := h.1
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn', ← timeConstant_nsmul] at ha
  have hb := (stripCost_bounds hj (n • p.1) p.2 w).trans h.2
  have hdist : (radius (n • p.1 + j • p.2 - n • p.1) : ℝ) = j := by
    rw [add_sub_cancel_left, ← point_norm, point_nsmul, norm_smul, point_norm, hp,
      Nat.cast_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hc := timeConstant_lipschitz ν (n • p.1 + j • p.2) (n • p.1)
  rw [hdist] at hc
  have hcn : (1458 : ℝ) * j ≤ ε * n :=
    mul_le_mul hε (Nat.cast_le.mpr hj) (Nat.cast_nonneg _) (by linarith)
  have hca := hc.trans hcn
  rw [abs_le] at ha hb hca ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hca.1, hca.2]

theorem crossing_subset_strips (ν : normalizedLaws) {q : Plane →ₗ[ℝ] ℝ}
    {a δ : ℝ} (ha : 0 ≤ a) (hq : ∀ u, q u ≤ a * ‖u‖)
    (hδ : 0 < δ) (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u)
    (hH : 2 < H) (margin : 8*δ + 2*a + 1458 < δ*(H : ℝ))
    (hM : 0 < M) (hn : 0 < n) (hε : 1458 ≤ δ*H*M/3) :
    crossing H (M*n) q δ ⊆ ⋃ p ∈ strips H M, stripFailure ν (δ*H*M/3) n p := by
  intro w hw
  obtain ⟨g, hg, hgrid, herr⟩ := crossing_grid_deviation ν ha hq hδ slack hH margin
    (Nat.mul_pos hM hn) hw
  obtain ⟨p, hp, j, hj, rfl⟩ := strips_cover hM hn hg hgrid
  refine Set.mem_biUnion hp ?_
  by_contra h
  have hsmall := strip_ok ν hn (strips_unit hp) hε h hj
  rw [Nat.cast_mul, Nat.cast_mul] at herr
  linarith only [herr, hsmall]

end ProofAtlas.FPP.Lattice

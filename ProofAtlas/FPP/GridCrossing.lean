module

public import ProofAtlas.FPP.Persistence

/-!
# Excluding fast crossings by estimates only on a grid

In Lemma 3.2 it suffices to control passage times on the grid lines of
spacing ℓ. A crossing has a first and a last encounter with these lines.
This reduces the number of sites whose costs must be controlled.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

def OnGrid (ℓ : ℕ) (x : Vertex) : Prop := (ℓ : ℤ) ∣ x.1 ∨ (ℓ : ℤ) ∣ x.2

/-- Closed tile with cell index i. -/
def tile (ℓ : ℕ) (i : Vertex) : Set Vertex :=
  {x | (i.1 * ℓ ≤ x.1 ∧ x.1 ≤ (i.1+1)*ℓ) ∧
       (i.2 * ℓ ≤ x.2 ∧ x.2 ≤ (i.2+1)*ℓ)}

variable {ℓ H : ℕ} {x y z i : Vertex} {w : Bond → ℝ≥0}

theorem mem_tile (hℓ : 0 < ℓ) (x : Vertex) : x ∈ tile ℓ (cell ℓ x) := by
  have hc (u : ℤ) : u / ℓ * ℓ ≤ u ∧ u ≤ (u / ℓ + 1) * ℓ := by
    have h : 0 < (ℓ : ℤ) := by omega
    exact ⟨Int.ediv_mul_le _ h.ne', (Int.lt_ediv_add_one_mul_self _ h).le⟩
  exact ⟨hc _, hc _⟩

theorem tile_small (hx : x ∈ tile ℓ i) (hy : y ∈ tile ℓ i) :
    ‖point x - point y‖ ≤ (ℓ : ℝ) := by
  rw [← point_sub, point_norm, Nat.cast_le]
  simp only [tile, Set.mem_ofPred_eq, radius, Prod.fst_sub, Prod.snd_sub, add_mul, one_mul] at *
  omega

theorem tile_zero (hx : x ∈ tile ℓ 0) : ‖point x‖ ≤ (ℓ : ℝ) := by
  simpa [point] using tile_small hx (show (0 : Vertex) ∈ tile ℓ 0 by simp [tile])

theorem from_origin_cell (hℓ : 0 < ℓ) (hx : x ∈ enlarged 0 ℓ 0) : cell ℓ x = 0 := by
  have h : 0 < (ℓ : ℤ) := by omega
  simp [enlarged, window] at hx
  exact Prod.ext (Int.ediv_eq_zero_of_lt hx.1.1 hx.1.2) (Int.ediv_eq_zero_of_lt hx.2.1 hx.2.2)

private theorem off_coordinate (hℓ : 0 < ℓ) {u : ℤ} (hu : ¬(ℓ : ℤ) ∣ u) :
    u / ℓ * ℓ < u ∧ u < (u / ℓ + 1) * ℓ := by
  have h : 0 < (ℓ : ℤ) := by omega
  refine ⟨(Int.ediv_mul_le _ h.ne').lt_of_ne ?_, Int.lt_ediv_add_one_mul_self _ h⟩
  exact fun he => hu ⟨u/ℓ, he.symm.trans (mul_comm _ _)⟩

theorem neighbor_in_tile (hℓ : 0 < ℓ) (hx : ¬OnGrid ℓ x) (hadj : taxicab x y = 1) :
    y ∈ tile ℓ (cell ℓ x) := by
  have h₁ := off_coordinate hℓ (not_or.mp hx).1
  have h₂ := off_coordinate hℓ (not_or.mp hx).2
  simp only [taxicab, tile, cell, Set.mem_ofPred_eq] at hadj ⊢
  omega

theorem off_same_cell (hℓ : 0 < ℓ) (hx : ¬OnGrid ℓ x) (hy : ¬OnGrid ℓ y)
    (hadj : taxicab x y = 1) : cell ℓ x = cell ℓ y := by
  have hc {u v : ℤ} (hu : ¬(ℓ : ℤ) ∣ u) (hv : ¬(ℓ : ℤ) ∣ v) (hd : (u-v).natAbs ≤ 1) :
      u / ℓ = v / ℓ := by
    have h : 0 < (ℓ : ℤ) := by omega
    obtain ⟨hu₁, hu₂⟩ := off_coordinate hℓ hu
    obtain ⟨hv₁, hv₂⟩ := off_coordinate hℓ hv
    apply le_antisymm <;> rw [Int.le_ediv_iff_mul_le h] <;> omega
  exact Prod.ext (hc (not_or.mp hx).1 (not_or.mp hy).1 (by unfold taxicab at hadj; omega))
    (hc (not_or.mp hx).2 (not_or.mp hy).2 (by unfold taxicab at hadj; omega))

theorem passage_step (w : Bond → ℝ≥0) (hadj : taxicab y z = 1) :
    passageTime z w ≤ passageTime y w + w s(y,z) := by
  rw [← tsub_le_iff_right]
  apply le_csInf (costSet_nonempty y w)
  rintro c ⟨b, h⟩
  rw [tsub_le_iff_right]
  exact passageTime_le ((h.enlarge (le_max_left b (max (radius y) (radius z)))).append
    (Trip.step ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hadj))

/-- At a visit to a grid point, time from the origin is paid for by the
initial tile budget plus the elapsed cost. Off the grid we keep a witness
in the same closed tile, unless the path has not left the initial tile. -/
private theorem grid_witness (hℓ : 0 < ℓ) (hx : x ∈ enlarged 0 ℓ 0)
    {l : List Bond} (p : Route (enlarged H ℓ 0) x y l) {C : ℝ}
    (init : ∀ u ∈ enlarged H ℓ 0, u ∈ tile ℓ 0 → OnGrid ℓ u → passageTime u w ≤ C) :
    (¬OnGrid ℓ y ∧ cell ℓ y = 0) ∨
    ((passageTime y w : ℝ) ≤ C + (l.map w).sum ∧
      ∃ g ∈ enlarged H ℓ 0, OnGrid ℓ g ∧ g ∈ tile ℓ (cell ℓ y) ∧
        (passageTime g w : ℝ) ≤ C + (l.map w).sum) := by
  induction p with
  | stay h =>
    have he := from_origin_cell hℓ hx
    by_cases hg : OnGrid ℓ x
    · have h0 := init x h (he ▸ mem_tile hℓ x) hg
      simp only [List.map_nil, List.sum_nil, NNReal.coe_zero, add_zero]
      exact .inr ⟨h0, x, h, hg, mem_tile hℓ x, h0⟩
    exact .inl ⟨hg, he⟩
  | @snoc y z l p hz hadj ih =>
    rw [List.map_cons, List.sum_cons, NNReal.coe_add]
    have hadj' : taxicab z y = 1 := by unfold taxicab at *; omega
    rcases ih with ⟨hy, he⟩ | ⟨hy, g, hg, hgrid, htile, hcost⟩
    · by_cases hgz : OnGrid ℓ z
      · have hz0 := init z hz (he ▸ neighbor_in_tile hℓ hy hadj) hgz
        have hle := hz0.trans (le_add_of_nonneg_right
          (add_nonneg (NNReal.coe_nonneg (w s(y,z))) (NNReal.coe_nonneg (l.map w).sum)))
        exact .inr ⟨hle, z, hz, hgz, mem_tile hℓ z, hle⟩
      exact .inl ⟨hgz, (off_same_cell hℓ hgz hy hadj').trans he⟩
    · have hnext : (passageTime z w : ℝ) ≤ C + ((w s(y,z) : ℝ) + (l.map w).sum) := by
        have hb := NNReal.coe_le_coe.mpr (passage_step w hadj)
        rw [NNReal.coe_add] at hb
        linarith only [hb, hy]
      refine .inr ⟨hnext, ?_⟩
      by_cases hgz : OnGrid ℓ z
      · exact ⟨z, hz, hgz, mem_tile hℓ z, hnext⟩
      by_cases hgy : OnGrid ℓ y
      · exact ⟨y, p.finish, hgy, neighbor_in_tile hℓ hgz hadj',
          by linarith only [hy, NNReal.coe_nonneg (w s(y,z))]⟩
      exact ⟨g, hg, hgrid, by rw [off_same_cell hℓ hgz hgy hadj']; exact htile,
        by linarith only [hcost, NNReal.coe_nonneg (w s(y,z))]⟩


/-- A fast crossing forces a deviation at an actual grid vertex. The
fixed aspect ratio can be chosen as large as needed before taking `ℓ → ∞`. -/
theorem crossing_grid_deviation (ν : normalizedLaws) {q : Plane →ₗ[ℝ] ℝ}
    {a δ : ℝ} (ha : 0 ≤ a) (hq : ∀ u, q u ≤ a * ‖u‖)
    (hδ : 0 < δ) (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u)
    (hH : 2 < H) (margin : 8*δ + 2*a + 1458 < δ*(H : ℝ)) (hℓ : 0 < ℓ)
    (hw : w ∈ crossing H ℓ q δ) :
    ∃ g ∈ enlarged H ℓ 0, OnGrid ℓ g ∧
      δ * (↑(H*ℓ : ℕ) : ℝ) < |(passageTime g w : ℝ) - timeConstant ν g| := by
  let R := (↑(H*ℓ : ℕ) : ℝ)
  by_contra! hall
  rw [crossing, Set.mem_iUnion₂] at hw
  obtain ⟨x, hx, hw⟩ := hw
  obtain ⟨y, ⟨hy, hr⟩, l, hp, hc⟩ := Set.mem_iUnion₂.mp hw
  have hmx : x ∈ tile ℓ 0 := from_origin_cell hℓ hx ▸ mem_tile hℓ x
  have hnorm : ‖point y - point x‖ = R := by rw [← point_sub, point_norm, hr]
  have hinit (u : Vertex) (hu : u ∈ enlarged H ℓ 0) (ht : u ∈ tile ℓ 0) (hg : OnGrid ℓ u) :
      (passageTime u w : ℝ) ≤ 1458 * (ℓ : ℝ) + δ * R := by
    have h1 := (abs_le.mp (hall u hu hg)).2
    have h2 := planeTime_le_norm ν (point u)
    rw [planeTime_point] at h2
    change _ - _ ≤ δ * R at h1
    linarith only [h1, h2, tile_zero ht]
  rcases grid_witness hℓ hx hp hinit with ⟨_, he⟩ | ⟨_, g, hg, hgrid, ht, htime⟩
  · have hh := tile_small (he ▸ mem_tile hℓ y : y ∈ tile ℓ 0) hmx
    rw [hnorm] at hh
    have hb : (ℓ : ℝ) < R := by
      unfold R
      exact_mod_cast (show ℓ < H*ℓ from by nlinarith)
    exact hb.not_ge hh
  have hdist := tile_small (mem_tile hℓ y) ht
  have hgap : ‖point y - point x - point g‖ ≤ 2 * (ℓ : ℝ) := by
    rw [sub_right_comm]
    apply (norm_sub_le _ _).trans
    linarith only [hdist, tile_zero hmx]
  have hlen : R ≤ 2 * (ℓ : ℝ) + ‖point g‖ := by
    rw [← hnorm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hgap _)
  have hqg := (hq _).trans (mul_le_mul_of_nonneg_left hgap ha)
  rw [map_sub] at hqg
  have hδg := mul_le_mul_of_nonneg_left hlen hδ.le
  have hlo := (abs_le.mp (hall g hg hgrid)).1
  have hs := slack (point g)
  rw [planeTime_point] at hs
  rw [point_sub] at hc
  have hmargin : (8*δ + 2*a + 1458) * ℓ < δ * R := by
    have hm := mul_lt_mul_of_pos_right margin (Nat.cast_pos.mpr hℓ)
    simpa only [R, Nat.cast_mul, mul_assoc] using hm
  change -(δ * R) ≤ _ at hlo
  change _ ≤ q _ + δ * R at hc
  linarith only [hmargin, hc, hs, hlo, hδg, hqg, htime]

end ProofAtlas.FPP.Lattice

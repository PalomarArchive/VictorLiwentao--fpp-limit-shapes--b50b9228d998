module

public import ProofAtlas.FPP.CellIndependence

/-! # Marking arbitrary nearest-neighbor lattice trips at successive exits -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open scoped NNReal

/-- The local origin for paths starting at `x`. -/
def corner (ℓ : ℕ) (x : Vertex) := base ℓ (cell ℓ x)

/-- The entire segment from `x` to `y`, in the enlarged starting cell. -/
def LocalTrip (H ℓ : ℕ) (w : Bond → ℝ≥0) (x y : Vertex) (t : ℝ≥0) : Prop :=
  ∃ l, Route (enlarged H ℓ 0) (x - corner ℓ x) (y - corner ℓ x) l ∧
    (l.map (shift (corner ℓ x) w)).sum = t

variable {H ℓ b : ℕ} {w : Bond → ℝ≥0} {x y z : Vertex} {u t : ℝ≥0}

theorem mem_local (hℓ : 0 < ℓ) (hy : radius (y - x) ≤ H * ℓ) :
    y - corner ℓ x ∈ enlarged H ℓ 0 := by
  rw [← enlarged_translate_iff H ℓ (cell ℓ x), corner, add_sub_cancel]
  exact near_mem_enlarged hℓ hy

theorem LocalTrip.start (H : ℕ) (hℓ : 0 < ℓ) (w : Bond → ℝ≥0) (x : Vertex) :
    LocalTrip H ℓ w x x 0 := by
  refine ⟨[], Route.stay (mem_local hℓ ?_), rfl⟩
  simp [radius]

theorem LocalTrip.extend (h : LocalTrip H ℓ w x y t) (hℓ : 0 < ℓ)
    (hadj : taxicab y z = 1) (hz : radius (z-x) ≤ H*ℓ) :
    LocalTrip H ℓ w x z (t + w s(y,z)) := by
  obtain ⟨l, hp, he⟩ := h
  have hd : taxicab (y - corner ℓ x) (z - corner ℓ x) = 1 := by
    simpa only [taxicab, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using hadj
  refine ⟨_, hp.snoc (mem_local hℓ hz) hd, ?_⟩
  rw [List.map_cons, List.sum_cons, he, add_comm]
  have hs : shift (corner ℓ x) w s(y - corner ℓ x, z - corner ℓ x) = w s(y,z) := by
    change w s(corner ℓ x + (y - corner ℓ x), corner ℓ x + (z - corner ℓ x)) = _
    rw [add_sub_cancel, add_sub_cancel]
  rw [hs]

theorem LocalTrip.threshold (h : LocalTrip H ℓ w x y t) (hℓ : 0 < ℓ)
    (hy : radius (y-x) = H*ℓ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ)
    (good : w ∉ badCell H ℓ q δ (cell ℓ x)) :
    q (point y - point x) + δ * (↑(H*ℓ : ℕ) : ℝ) ≤ t := by
  obtain ⟨l, hp, he⟩ := h
  apply le_of_not_gt
  intro hcheap
  apply good
  rw [badCell, Set.mem_preimage, crossing, Set.mem_iUnion₂]
  refine ⟨x - corner ℓ x, mem_local hℓ (by simp [radius]), Set.mem_iUnion₂.mpr
    ⟨y - corner ℓ x, ⟨hp.finish, ?_⟩, l, hp, ?_⟩⟩
  · rwa [sub_sub_sub_cancel_right]
  · rw [sub_sub_sub_cancel_right, point_sub]
    exact (congrArg NNReal.toReal he).trans_le hcheap.le

/-- A state at the current vertex of the original trip. The last mark has
a possibly empty unfinished segment which is still strictly inside radius R. -/
def Marked (H ℓ : ℕ) (w : Bond → ℝ≥0) (z : Vertex) (u : ℝ≥0) : Prop :=
  ∃ (J : ℕ) (p : ℕ → Vertex) (c : ℕ → ℝ≥0) (r : ℝ≥0),
    p 0 = 0 ∧
    (∀ j < J, radius (p (j+1) - p j) = H*ℓ ∧ LocalTrip H ℓ w (p j) (p (j+1)) (c j)) ∧
    radius (z - p J) < H*ℓ ∧ LocalTrip H ℓ w (p J) z r ∧
    (∑ j ∈ Finset.range J, c j) + r = u

theorem Marked.start (hH : 0 < H) (hℓ : 0 < ℓ) (w : Bond → ℝ≥0) : Marked H ℓ w 0 0 := by
  refine ⟨0, 0, 0, 0, rfl, by simp, ?_, LocalTrip.start H hℓ w _, by simp⟩
  simpa [radius] using Nat.mul_pos hH hℓ

theorem Marked.extend (h : Marked H ℓ w y u) (hℓ : 0 < ℓ) (hH : 0 < H)
    (hadj : taxicab y z = 1) : Marked H ℓ w z (u + w s(y,z)) := by
  obtain ⟨J, p, c, r, hp, hall, hy, hlast, rfl⟩ := h
  have hz : radius (z - p J) ≤ H*ℓ := by
    simp only [radius, taxicab, Prod.fst_sub, Prod.snd_sub] at hy hadj ⊢
    omega
  have hnew := hlast.extend hℓ hadj hz
  rcases hz.eq_or_lt with he | hl
  · let p' := Function.update p (J+1) z
    let c' := Function.update c J (r + w s(y,z))
    have hprev (j : ℕ) (hj : j ≤ J) : p' j = p j := Function.update_of_ne (by omega) _ _
    have hcost (j : ℕ) (hj : j < J) : c' j = c j := Function.update_of_ne hj.ne _ _
    have hend : p' (J+1) = z := Function.update_self _ _ _
    refine ⟨J+1, p', c', 0, (hprev 0 (Nat.zero_le J)).trans hp, ?_, ?_,
      by rw [hend]; exact LocalTrip.start H hℓ w z, ?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · rw [hend, hprev _ le_rfl]
        exact ⟨he, by rw [show c' _ = _ from Function.update_self _ _ _]; exact hnew⟩
      · rw [hprev _ hj', hprev _ hj'.le, hcost _ hj']
        exact hall _ hj'
    · rw [hend, sub_self]
      simpa [radius] using Nat.mul_pos hH hℓ
    · have heq : ∑ j ∈ Finset.range J, c' j = ∑ j ∈ Finset.range J, c j :=
        Finset.sum_congr rfl fun j hj => hcost _ (Finset.mem_range.mp hj)
      rw [add_zero, Finset.sum_range_succ, heq, show c' J = _ from Function.update_self _ _ _,
        add_assoc]
  · exact ⟨J, p, c, _, hp, hall, hl, hnew, (add_assoc _ _ _).symm⟩

theorem Marked.follow (hℓ : 0 < ℓ) (hH : 0 < H) (trip : Trip b w x z t)
    (h : Marked H ℓ w x u) : Marked H ℓ w z (u + t) := by
  induction trip generalizing u with
  | stay => rwa [add_zero]
  | step _ _ hadj => exact h.extend hℓ hH hadj
  | append _ _ ih₁ ih₂ => rw [← add_assoc]; exact ih₂ (ih₁ h)

theorem Trip.marked (trip : Trip b w 0 z t) (hH : 0 < H) (hℓ : 0 < ℓ) :
    Marked H ℓ w z t := by
  simpa only [zero_add] using (Marked.start hH hℓ w).follow hℓ hH trip

end ProofAtlas.FPP.Lattice

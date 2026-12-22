module

public import ProofAtlas.FPP.LayerBounds

/-! # Selecting the thresholds and sizes of the jumps, in descending order -/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Layers
open Set Finset
open scoped NNReal ENNReal

variable {j : ℕ} {S : Slot j → ℝ} {ε : ℝ≥0}

private theorem budget (c d : Fin j → ℝ≥0) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (A : Finset (Fin j)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (l u : Fin j → ℝ≥0) (H : ℝ≥0), 0 < H ∧ H + ∑ i ∈ A, u i < δ ∧
      ∀ i ∈ A, 0 < l i ∧ l i < u i ∧
        l i + (H + ∑ r ∈ A, if i < r then u r else 0) < c i * u i ∧
        H + ∑ r ∈ A, (if i < r then u r else 0) < d i * l i := by
  induction A using Finset.induction_on_min generalizing δ with
  | empty =>
    obtain ⟨H,hH,hH'⟩ := exists_between hδ
    exact ⟨0,0,H,hH,by simpa using hH',by simp⟩
  | insert i A hi ih =>
    have hi' : i ∉ A := fun h => lt_irrefl _ (hi _ h)
    obtain ⟨U,hU,hU'⟩ := exists_between hδ
    obtain ⟨L,hL,hL'⟩ := exists_between (lt_min hU (mul_pos (hc i) hU))
    obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hL'
    obtain ⟨a,ha,ha'⟩ := exists_pos_add_of_lt' hU'
    obtain ⟨b,hb,hb'⟩ := exists_pos_add_of_lt' hl₂
    obtain ⟨l,u,H,hH,hr,ht⟩ := ih (lt_min ha (lt_min hb (mul_pos (hd i) hL)))
    obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr
    obtain ⟨hr₄,hr₃⟩ := lt_min_iff.mp hr₂
    let u' := Function.update u i U
    let l' := Function.update l i L
    have he (r) (hr : r ∈ A) : u' r = u r := Function.update_of_ne (hi r hr).ne' U u
    have he' (r) (hr : r ∈ A) : l' r = l r := Function.update_of_ne (hi r hr).ne' L l
    have hu : u' i = U := Function.update_self ..
    have hl : l' i = L := Function.update_self ..
    refine ⟨l',u',H,hH,?_,?_⟩
    · rw [Finset.sum_insert hi',hu,Finset.sum_congr (s₂ := A) rfl he, ← ha',
        add_left_comm]
      exact add_lt_add_right hr₁ U
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · have heq : (∑ r ∈ insert k A, if k < r then u' r else 0) = ∑ r ∈ A, u r := by
        rw [Finset.sum_insert hi',ite_eq_right (lt_irrefl _),zero_add]
        exact Finset.sum_congr rfl fun r h => by rw [ite_eq_left (hi r h),he r h]
      rw [hu,hl,heq,← hb']
      exact ⟨hL,hl₁,add_lt_add_right hr₄ L,hr₃⟩
    · have heq : (∑ r ∈ insert i A, if k < r then u' r else 0) =
          ∑ r ∈ A, if k < r then u r else 0 := by
        rw [Finset.sum_insert hi',ite_eq_right (hi k hk).asymm,zero_add]
        exact Finset.sum_congr rfl fun r h => by rw [he r h]
      rw [he k hk,he' k hk,heq]
      exact ht k hk

/-- Input intervals, with positive reserves for later jumps and the base. -/
structure Plan (S : Slot j → ℝ) (ε : ℝ≥0) where
  ordered : Ordered S
  P : Fin j → ℝ≥0
  Q : Fin j → ℝ≥0
  p_even : ∀ i, P i < contactThreshold (S (even i))
  q_even : ∀ i, contactThreshold (S (even i)) < Q i
  q_odd : ∀ i, Q i < contactThreshold (S (odd i))
  p_next : ∀ i r, i < r → contactThreshold (S (odd r)) < P i
  p_last : ∀ i, contactThreshold (S none) < P i
  l : Fin j → ℝ≥0
  u : Fin j → ℝ≥0
  H : ℝ≥0
  H_pos : 0 < H
  l_pos : ∀ i, 0 < l i
  lt_u : ∀ i, l i < u i
  small : H + ∑ i, u i < 1
  room : H + ∑ i, u i < ε
  odd_gap : ∀ i, (l i:ℝ) + H + tail u i < excess (S (odd i)) (Q i) * u i
  even_gap : ∀ i, (H:ℝ) + tail u i < excess (S (even i)) (P i) * l i

theorem Ordered.plan (hS : Ordered S) (hε : 0 < ε) : Nonempty (Plan S ε) := by
  have hp (i : Fin j) : ∃ p : ℝ≥0, p < contactThreshold (S (even i)) ∧
      contactThreshold (S none) < p ∧ ∀ r, i < r → contactThreshold (S (odd r)) < p := by
    let T := insert (contactThreshold (S none))
      ((Finset.univ.filter (i < ·)).image fun r => contactThreshold (S (odd r)))
    have ht : T.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image T id ht
    have hq' : q < contactThreshold (S (even i)) := by
      rcases mem_insert.mp hq with rfl | h
      · exact hS.last i
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact hS.previous i r (Finset.mem_filter.mp hr).2
    obtain ⟨p,h,h'⟩ := exists_between hq'
    refine ⟨p,h',(hmax _ (Finset.mem_insert_self ..)).trans_lt h, fun r hr =>
      (hmax _ ?_).trans_lt h⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hr⟩))
  choose P hp₁ hp₂ hp₃ using hp
  choose Q hq₁ hq₂ using fun i => exists_between (hS.pair i)
  let c (i) := excess (S (odd i)) (Q i)
  let d (i) := excess (S (even i)) (P i)
  have hc (i) : 0 < c i := excess_pos (hS.mem _) (hq₂ i)
  have hd (i) : 0 < d i := excess_pos (hS.mem _) (hp₁ i)
  obtain ⟨l,u,H,hH,hr,ht⟩ := budget (fun i => (c i).toNNReal) (fun i => (d i).toNNReal)
    (fun i => Real.toNNReal_pos.mpr (hc i)) (fun i => Real.toNNReal_pos.mpr (hd i))
    Finset.univ (lt_min zero_lt_one hε)
  refine ⟨⟨hS,P,Q,hp₁,hq₁,hq₂,hp₃,hp₂,l,u,H,hH,
    fun i => (ht i (mem_univ _)).1,fun i => (ht i (mem_univ _)).2.1,
    (lt_min_iff.mp hr).1,(lt_min_iff.mp hr).2,?_,?_⟩⟩
  · intro i
    have h := NNReal.coe_lt_coe.mpr (ht i (mem_univ _)).2.2.1
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (hc i).le] at h
    rw [add_assoc]
    exact h
  · intro i
    have h := NNReal.coe_lt_coe.mpr (ht i (mem_univ _)).2.2.2
    rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (hd i).le] at h
    exact h

end ProofAtlas.FPP.Lattice.Layers

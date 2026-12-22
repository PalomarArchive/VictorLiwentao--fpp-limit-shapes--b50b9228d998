module

public import ProofAtlas.FPP.PositiveFlux
public import ProofAtlas.FPP.Paths

/-!
# Coarse cells along a simple path

For the finite-law stability estimate we need to control path length.
Keep every visited cell, including cells of excursions. The set of k
cells has a visiting walk of length 2k obtained by adding a two-step
excursion for each new cell. Outside rare overloaded walks we can
charge a fixed fraction of these cells to edges of positive cost.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Animal

open Finset MeasureTheory ProbabilityTheory Explore
open scoped NNReal ENNReal

variable {k d ℓ : ℕ} {i x y z : Vertex} {S V : Finset Vertex} {l : List Bond}
  {w : Environment}

private theorem start_step {H : ℕ} {i j : Vertex} (h : j - i ∈ steps H) (hs : S ∈ starts H k j) :
    insert i S ∈ starts H (k+1) i := by
  rw [starts, mem_biUnion]
  exact ⟨_,h,mem_image.mpr ⟨S,by rwa [add_sub_cancel],rfl⟩⟩

private theorem single_walk (H : ℕ) (j : Vertex) (h0 : j-j ∈ steps H) :
    {j} ∈ starts H 2 j := by
  have h1 := start_step (k:=0) (S:=∅) h0 (by simp [starts])
  have h2 := start_step (k:=1) (S:=insert j ∅) h0 h1
  rw [insert_idem] at h2
  exact h2

theorem insert_walk (hs : S ∈ starts 4 k i) (hx : x ∈ S)
    (hy : y-x ∈ steps 4) (hy' : x-y ∈ steps 4) :
    insert y S ∈ starts 4 (k+2) i := by
  induction k generalizing S i with
  | zero => simp [starts] at hs; simp [hs] at hx
  | succ k ih =>
    rw [starts, mem_biUnion] at hs
    obtain ⟨v,hv,hs⟩ := hs
    obtain ⟨s,h,he⟩ := mem_image.mp hs
    subst S
    have hi : i+v-i ∈ steps 4 := by rwa [add_sub_cancel_left]
    rcases mem_insert.mp hx with rfl | hx
    · have hh := start_step hy (start_step hy' (start_step hi h))
      simpa only [insert_comm x y, insert_idem] using hh
    · rw [insert_comm]
      exact start_step hi (ih h hx)

/-- Reaching a vertex in a new cell changes the length of the visiting
walk by two. Revisiting a cell leaves it unchanged. -/
@[irreducible] def walkedAt (H ℓ : ℕ) (S : Finset Vertex) : Prop :=
  let T := S.image (cell ℓ)
  T ∈ starts H (2*T.card) (0:Vertex)

abbrev walked := walkedAt 4

theorem walkedAt_zero (H ℓ : ℕ) : walkedAt H ℓ {0} := by
  simp only [walkedAt,image_singleton,card_singleton,mul_one,
    show cell ℓ 0 = 0 by simp [cell]]
  exact single_walk H 0 (by simp [steps]; omega)

theorem walked_insert (hℓ : 0 < ℓ) (hs : walked ℓ S) (hx : x ∈ S) (hadj : taxicab x y = 1) :
    walked ℓ (insert y S) := by
  unfold walked walkedAt at *
  simp only [image_insert]
  by_cases h : cell ℓ y ∈ S.image (cell ℓ)
  · rwa [insert_eq_of_mem h]
  rw [card_insert_of_notMem h, Nat.mul_add, Nat.mul_one]
  apply insert_walk hs (mem_image_of_mem _ hx)
  · exact cell_step hℓ (by simp only [radius, taxicab, Prod.fst_sub, Prod.snd_sub] at *; omega)
  · exact cell_step hℓ (by simp only [radius, taxicab, Prod.fst_sub, Prod.snd_sub] at *; omega)

def closedCount (w : Environment) (l : List Bond) : ℕ := l.countP (fun e => decide (w e ≠ 0))

/-- Each component of the open part of the walk is linked to a
representative. There are at most one plus the closed-edge count. -/
theorem search_facts (hℓ : 0 < ℓ) (w : Environment) (h : l ∈ search d V 0 y) :
    ∃ S ⊆ V, y ∈ S ∧ S.card = l.length+1 ∧ walked ℓ S ∧
      ∃ A : Finset Vertex, A.card ≤ closedCount w l + 1 ∧
        ∀ u ∈ S, ∃ v ∈ A, Link Set.univ w u v := by
  induction d generalizing V y l with
  | zero => simp [search] at h
  | succ d ih =>
    rw [search] at h
    by_cases hy : y ∈ V
    swap
    · simp [hy] at h
    rw [ite_eq_right (not_not.mpr hy)] at h
    by_cases he : (0:Vertex) = y
    · rw [ite_eq_left he] at h
      obtain rfl := mem_singleton.mp h
      subst y
      refine ⟨{0}, singleton_subset_iff.mpr hy, mem_singleton_self _, rfl, ?_,
        {0}, by simp, ?_⟩
      · exact walkedAt_zero 4 ℓ
      · intro u hu
        exact ⟨u,hu,Link.refl (Set.mem_univ _)⟩
    rw [ite_eq_right he] at h
    obtain ⟨x,_,hp⟩ := mem_biUnion.mp h
    split_ifs at hp with hadj
    swap
    · simp at hp
    obtain ⟨p,hpp,rfl⟩ := mem_image.mp hp
    obtain ⟨S,hS,hx,hs,hw,A,ha,hc⟩ := ih hpp
    have hn : y ∉ S := fun h => (notMem_erase _ _) (hS h)
    refine ⟨insert y S, insert_subset hy (hS.trans (erase_subset _ _)), mem_insert_self _ _,
      by rw [card_insert_of_notMem hn, hs, List.length_cons], walked_insert hℓ hw hx hadj, ?_⟩
    by_cases ho : w s(x,y) = 0
    · refine ⟨A, by simpa [closedCount, List.countP_cons, ho] using ha, fun u hu => ?_⟩
      rcases mem_insert.mp hu with rfl | hu
      · obtain ⟨v,hv,hl⟩ := hc x hx
        exact ⟨v,hv,(Link.step (Set.mem_univ _) (Set.mem_univ _) hadj ho).symm.trans hl⟩
      exact hc _ hu
    · refine ⟨insert y A, ?_, fun u hu => ?_⟩
      · have hle := card_insert_le y A
        simp only [closedCount, List.countP_cons, ho, ne_eq, not_false_eq_true, decide_true,
          ite_true] at ha ⊢
        omega
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨u,mem_insert_self _ _, Link.refl (Set.mem_univ _)⟩
      obtain ⟨v,hv,hl⟩ := hc u hu
      exact ⟨v,mem_insert_of_mem hv,hl⟩

theorem good_link_short (hℓ : 0 < ℓ) (hgood : w ∉ badCell 4 ℓ 0 0 (cell ℓ x))
    (h : Link Set.univ w x y) : radius (y-x) < 4*ℓ ∧ LocalTrip 4 ℓ w x y 0 := by
  obtain ⟨l,p,hp⟩ := h
  induction p with
  | stay => exact ⟨by simp [radius,hℓ],LocalTrip.start _ hℓ _ _⟩
  | @snoc u v l p _ hadj ih =>
    obtain ⟨hr,ht⟩ := ih (fun _ he => hp _ (List.mem_cons_of_mem _ he))
    have hv : radius (v-x) ≤ 4*ℓ := by
      simp only [radius,taxicab,Prod.fst_sub,Prod.snd_sub] at hr hadj ⊢
      omega
    have ht' := ht.extend hℓ hadj hv
    rw [hp _ List.mem_cons_self, add_zero] at ht'
    refine ⟨hv.lt_of_ne (fun he => hgood ?_),ht'⟩
    obtain ⟨l',hp',he'⟩ := ht'
    rw [badCell, Set.mem_preimage, crossing, Set.mem_iUnion₂]
    refine ⟨x - corner ℓ x, mem_local hℓ (by simp [radius]), Set.mem_iUnion₂.mpr
      ⟨v - corner ℓ x, ⟨hp'.finish, ?_⟩, l', hp', ?_⟩⟩
    · rwa [sub_sub_sub_cancel_right]
    · change (((l'.map (shift (corner ℓ x) w)).sum : ℝ≥0) : ℝ) ≤ _
      simp [he']

theorem cells_count (S : Finset Vertex) (hℓ : 0 < ℓ) :
    S.card ≤ (S.image (cell ℓ)).card * ℓ^2 := by
  let F := fun i => (originCell ℓ).image (fun u => base ℓ i + u)
  have hsub : S ⊆ (S.image (cell ℓ)).biUnion F := by
    intro x hx
    have hm : x-corner ℓ x ∈ enlarged 0 ℓ 0 := mem_local hℓ (by simp [radius])
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_image.mpr
      ⟨x-corner ℓ x, originCell_mem hm, add_sub_cancel _ _⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _
    fun _ _ => card_image_le.trans_eq (originCell_card ℓ))

def rareCells (ℓ : ℕ) (k : ℕ) : Set Environment :=
  ⋃ T ∈ starts 4 k 0, overload (Fintype.card (Colors 4)) 484 k (badCell 4 ℓ 0 0) T

theorem charge_cells {A : Finset Vertex} (hℓ : 0 < ℓ)
    (hw : walked ℓ S) (hc : ∀ u ∈ S, ∃ v ∈ A, Link Set.univ w u v)
    (hr : w ∉ rareCells ℓ (2*(S.image (cell ℓ)).card)) :
    (S.image (cell ℓ)).card ≤ 242 * A.card := by
  classical
  let T := S.image (cell ℓ)
  let F := fun v => (steps 4).image (fun d => cell ℓ v + d)
  let B := badStarts (badCell 4 ℓ 0 0) T w
  have hsub : T ⊆ B ∪ A.biUnion F := by
    intro i hi
    by_cases hb : w ∈ badCell 4 ℓ 0 0 i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hb⟩)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,hl⟩ := hc _ hu
    have hdist := (good_link_short hℓ hb hl).1
    have hdist' : radius (u-v) ≤ 4*ℓ := by
      simp only [radius,Prod.fst_sub,Prod.snd_sub] at hdist ⊢
      omega
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_image.mpr
      ⟨_,cell_step hℓ hdist',add_sub_cancel _ _⟩⟩)
  have hv := card_biUnion_le_card_mul A F 121 (fun _ _ =>
    card_image_le.trans_eq ((card_steps _).trans (by rw [card_colors]; norm_num)))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hv B.card))
  have hb : ¬ Fintype.card (Colors 4) * (2*T.card) ≤ 484 * B.card := by
    intro hh
    apply hr
    unfold walked walkedAt at hw
    exact Set.mem_iUnion₂.mpr ⟨T,hw,hh⟩
  rw [card_colors] at hb
  change T.card ≤ _
  omega

theorem length_or_rare (hℓ : 0 < ℓ) (w : Environment) (h : l ∈ paths V 0 y) :
    (l.length ≤ 242 * (closedCount w l + 1) * ℓ^2) ∨
    ∃ k : ℕ, w ∈ rareCells ℓ k ∧ l.length ≤ k * ℓ^2 := by
  obtain ⟨S,_,_,hs,hw,A,ha,hc⟩ := search_facts hℓ w h
  have hlen := (show l.length ≤ S.card by omega).trans (cells_count S hℓ)
  by_cases hr : w ∈ rareCells ℓ (2*(S.image (cell ℓ)).card)
  · exact Or.inr ⟨_,hr,hlen.trans (Nat.mul_le_mul_right _ (by omega))⟩
  exact Or.inl (hlen.trans (Nat.mul_le_mul_right _
    ((charge_cells hℓ hw hc hr).trans (Nat.mul_le_mul_left _ ha))))

end ProofAtlas.FPP.Lattice.Animal

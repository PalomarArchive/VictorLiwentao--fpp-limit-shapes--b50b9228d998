module

public import ProofAtlas.FPP.Cubical

/-!
# The cubical sign lemma

Sum the cochain over the whole grid. Each axis telescopes to the two
opposing faces. The first coordinate label is zero on its lower face and
one on its upper face. All other faces have a constant label still in the
remaining list. Thus the sum reduces to the upper face in the first axis
and equals one by induction. A cell with nonzero count must see a change
in each label.
-/

@[expose] public section
namespace ProofAtlas.FPP.Cubical
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Sum a function of the lower corner over all unit cells, in order l. -/
def gridSum (n : ℕ) : List ι → Grid ι → (Grid ι → ZMod 2) → ZMod 2
  | [], x, f => f x
  | i::l, x, f => ∑ k ∈ range n, gridSum n l (shift x i k) f

variable {l r : List ι} {i : ι} {n : ℕ} {x : Grid ι}

theorem gridSum_perm (h : l.Perm r) (n : ℕ) (x : Grid ι) (f : Grid ι → ZMod 2) :
    gridSum n l x f = gridSum n r x f := by
  induction h generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    rw [gridSum,gridSum]
    exact sum_congr rfl fun _ _ => ih _
  | swap i j l =>
    simp only [gridSum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by rw [shift_comm]
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)

theorem gridSum_add (n : ℕ) (l : List ι) (x : Grid ι) (f g : Grid ι → ZMod 2) :
    gridSum n l x (fun y => f y + g y) = gridSum n l x f + gridSum n l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [gridSum, ih, sum_add_distrib]

@[simp] theorem gridSum_zero (n : ℕ) (l : List ι) (x : Grid ι) :
    gridSum n l x (fun _ => 0) = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [gridSum, ih]

theorem gridSum_sum (n : ℕ) (l : List ι) (x : Grid ι) (S : Finset ι) (f : ι → Grid ι → ZMod 2) :
    gridSum n l x (fun y => ∑ j ∈ S, f j y) = ∑ j ∈ S, gridSum n l x (f j) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [gridSum, ih]
    rw [sum_comm]

theorem gridSum_congr (hi : i ∉ l) (n : ℕ) (x : Grid ι) {f g : Grid ι → ZMod 2}
    (he : ∀ y, y i = x i → f y = g y) : gridSum n l x f = gridSum n l x g := by
  induction l generalizing x with
  | nil => exact he _ rfl
  | cons j l ih =>
    obtain ⟨hij,hil⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    rw [gridSum,gridSum]
    exact sum_congr rfl fun k _ => ih hil _ fun y hy => he y (by simpa [shift,hij] using hy)

theorem gridSum_shift (n : ℕ) (l : List ι) (x : Grid ι) (i : ι) (k : ℕ)
    (f : Grid ι → ZMod 2) :
    gridSum n l x (fun y => f (shift y i k)) = gridSum n l (shift x i k) f := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [gridSum, ih]
    exact sum_congr rfl fun _ _ => by rw [shift_comm]

theorem telescope (hi : i ∈ l) (n : ℕ) (x : Grid ι) (f : Grid ι → ZMod 2) :
    gridSum n l x (fun y => f (shift y i 1) + f y) =
      gridSum n (l.erase i) (shift x i n) f + gridSum n (l.erase i) x f := by
  rw [gridSum_perm (List.perm_cons_erase hi), gridSum]
  simp only [gridSum_add, gridSum_shift, shift_add]
  simpa only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,shift_zero] using
    sum_range_sub (fun k => gridSum n (l.erase i) (shift x i k) f) n

theorem stokes (n : ℕ) (l : List ι) (x : Grid ι) (f : Form ι) :
    gridSum n l x (d f l.toFinset) =
      ∑ i ∈ l.toFinset,
        (gridSum n (l.erase i) (shift x i n) (f (l.toFinset.erase i)) +
          gridSum n (l.erase i) x (f (l.toFinset.erase i))) := by
  unfold d
  rw [gridSum_sum]
  exact sum_congr rfl fun j hj => telescope (List.mem_toFinset.mp hj) _ _ _

variable {u : ι → Grid ι → ZMod 2}

def Faces (n : ℕ) (u : ι → Grid ι → ZMod 2) : Prop :=
  ∀ i y, (y i = 0 → u i y = 0) ∧ (y i = n → u i y = 1)

theorem side_zero (hu : Faces n u) (h : i ∈ l) {S : Finset ι} (hi : i ∉ S)
    (hx : x i = 0 ∨ x i = n) : count u l S x = 0 := by
  have hf : ∀ y, cell S x y → y i = x i := by
    intro y hy
    have h' := hy i
    rw [ite_eq_right hi,Nat.add_zero] at h'
    exact le_antisymm h'.2 h'.1
  rcases hx with hx | hx
  · exact count_zero h 0 fun y hy => (hu i y).1 ((hf y hy).trans hx)
  · exact count_zero h 1 fun y hy => (hu i y).2 ((hf y hy).trans hx)

theorem side_sum_zero (hu : Faces n u) (h : i ∈ l) {S : Finset ι} (hi : i ∉ S)
    (hr : i ∉ r) (hx : x i = 0 ∨ x i = n) (j : ι) :
    gridSum n r x (fun y => u j y * count u l S y) = 0 := by
  refine (gridSum_congr hr n x (g := fun _ => 0) ?_).trans (gridSum_zero _ _ _)
  intro y hy
  rw [side_zero hu h hi (x := y) (by rwa [hy]), mul_zero]

theorem odd_count (hu : Faces n u) (hl : l.Nodup) (hx : ∀ i ∈ l, x i = 0) :
    gridSum n l x (count u l l.toFinset) = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hx' := hx i (List.mem_cons_self ..)
    rw [count, stokes, sum_eq_single_of_mem i (by simp)]
    · rw [List.erase_cons_head, List.toFinset_cons, erase_insert (by simpa using hi)]
      have hu' : shift x i n i = n := by simp [shift,hx']
      rw [gridSum_congr hi n (shift x i n) (g := count u l l.toFinset)
        (fun y hy => by rw [(hu i y).2 (hy.trans hu'),one_mul])]
      rw [gridSum_congr hi n x (g := fun _ => 0)
        (fun y hy => by rw [(hu i y).1 (hy.trans hx'),zero_mul]),gridSum_zero,add_zero]
      apply ih hl'
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [shift,hji,hx j (List.mem_cons_of_mem _ hj)]
    · intro j hj hji
      have hj' := List.mem_toFinset.mp hj
      have hxj := hx j hj'
      have hjl := (List.mem_cons.mp hj').resolve_left hji
      rw [side_sum_zero hu hjl (notMem_erase _ _) hl.not_mem_erase
          (Or.inr (by simp [shift,hxj])),
        side_sum_zero hu hjl (notMem_erase _ _) hl.not_mem_erase (Or.inl hxj),add_zero]

theorem gridSum_ne_zero {f : Grid ι → ZMod 2} (hl : l.Nodup) (hx : ∀ i ∈ l, x i = 0)
    (h : gridSum n l x f ≠ 0) :
    ∃ y, f y ≠ 0 ∧ ∀ i, (i ∈ l → y i < n) ∧ (i ∉ l → y i = x i) := by
  induction l generalizing x with
  | nil => exact ⟨x,h,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    rw [gridSum] at h
    obtain ⟨k,hk,h⟩ := exists_ne_zero_of_sum_ne_zero h
    have hx' (j) (hj : j ∈ l) : shift x i k j = 0 := by
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [shift,hji,hx j (List.mem_cons_of_mem _ hj)]
    obtain ⟨y,hy,hy'⟩ := ih hl' hx' h
    refine ⟨y,hy,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [((hy' i).2 hi),shift,hx i (List.mem_cons_self ..),mem_range.mp hk]
    · simpa [shift,hj] using hy' j

/-- A fully mixed cell exists, with no dimension restriction. -/
theorem mixed_cell [Fintype ι] (hu : Faces n u) :
    ∃ x : Grid ι, (∀ i, x i < n) ∧
      ∀ i, ∃ y, cell univ x y ∧ u i y ≠ u i x := by
  let l : List ι := (univ : Finset ι).toList
  have hl : l.Nodup := nodup_toList _
  have hx (i : ι) (_ : i ∈ l) : (0 : Grid ι) i = 0 := rfl
  obtain ⟨x,h,h'⟩ := gridSum_ne_zero hl hx (by rw [odd_count hu hl hx]; exact one_ne_zero :
    gridSum n l 0 (count u l l.toFinset) ≠ 0)
  have he : l.toFinset = univ := toList_toFinset _
  rw [he] at h
  refine ⟨x,fun i => (h' i).1 (by simp [l]),fun i => ?_⟩
  by_contra! hc
  exact h (count_zero (i := i) (l := l) (by simp [l]) (u i x) hc)

end ProofAtlas.FPP.Cubical

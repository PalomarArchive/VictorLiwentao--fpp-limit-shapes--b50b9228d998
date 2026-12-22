module

public import ProofAtlas.FPP.Search

/-!
# From the level to the lower row by rational arithmetic

The separation constraint implies that the numerator of each reduced
coordinate has absolute value at most n². The zero vector is inserted
directly, without any probability computation.
-/

@[expose] public section

open Finset
namespace ProofAtlas.FPP.Lattice.LowerSearch
open Rounding

variable {n : ℕ}

def coordinates (n : ℕ) : Finset ℚ :=
  ((Icc (-((n : ℤ)^2)) ((n : ℤ)^2)) ×ˢ Icc 1 n).image
    fun p => (p.1 : ℚ) / p.2

theorem mem_coordinates {q : ℚ} (hd : q.den ≤ n) (hq : |(q : ℝ)| ≤ n) :
    q ∈ coordinates n := by
  have h : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
  have hnum : |(q.num : ℝ)| ≤ (n : ℝ)^2 := by
    rw [← h, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sq]
    exact mul_le_mul (Nat.cast_le.mpr hd) hq (abs_nonneg _) (Nat.cast_nonneg _)
  refine mem_image.mpr ⟨(q.num,q.den), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ?_),
    mem_Icc.mpr ⟨q.den_pos,hd⟩⟩, Rat.num_div_den _⟩
  exact_mod_cast hnum

def stages (n : ℕ) : Finset ℕ := Icc 1 n

def passes (c : Counts n) (q : ℚ × ℚ) : Bool :=
  decide (∃ j ∈ stages n, ∃ H ∈ stages n, ∃ ℓ ∈ stages n, H*ℓ ≤ n ∧
    4*size q ≤ (1 / (j : ℚ)) * H ∧ fastProbability c q j H ℓ < beta q H j)

def certified (c : Counts n) : Finset (ℚ × ℚ) :=
  ((coordinates n) ×ˢ (coordinates n)).filter fun q =>
    q ≠ 0 ∧ q.1.den ≤ n ∧ q.2.den ≤ n ∧ size q ≤ 1458 ∧ 4 * size q ≤ n ∧ passes c q

private theorem size_le (q : ℚ × ℚ) {j H ℓ : ℕ} (hj : 0 < j) (hℓ : 0 < ℓ)
    (hb : H * ℓ ≤ n) (hs : 4 * coeffNorm q ≤ 1 / (j : ℝ) * H) :
    4 * size q ≤ n := by
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_ofNat, size_eq, Rat.cast_natCast]
  have h' : 1 / (j : ℝ) ≤ 1 := one_div_le_one_div_of_le one_pos (by exact_mod_cast hj)
    |>.trans (by simp)
  exact hs.trans ((mul_le_of_le_one_left (Nat.cast_nonneg H) h').trans
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right H hℓ).trans hb)))

theorem certified_iff (hn : 0 < n) (c : {c // c ∈ enumerate n}) (q : ℚ × ℚ) :
    q ∈ certified c.val ↔ q ≠ 0 ∧ q ∈ kept (decode hn c) n := by
  have hs : size q ≤ 1458 ↔ coeffNorm q ≤ 1458 := by
    rw [← Rat.cast_le (K := ℝ), size_eq, Rat.cast_ofNat]
  have he (j H : ℕ) : 4*size q ≤ (1 / (j : ℚ))*H ↔
      4*coeffNorm q ≤ (1 / (j : ℝ))*H := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, size_eq]
    push_cast
    rfl
  rw [certified, mem_filter, mem_product]
  simp only [hs, passes, decide_eq_true_eq]
  simp only [stages,
    mem_Icc, he, accept_iff hn, kept, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hq, hx, hy, ha, _, j, hj, H, hH, ℓ, hℓ, hb, hsep, hp⟩
    exact ⟨hq,hx,hy,ha,j,H,ℓ,hj.1,hj.2,hH.1,hℓ.1,hb,hsep,hp⟩
  · rintro ⟨hq,hx,hy,ha,j,H,ℓ,hj,hjn,hH,hℓ,hb,hsep,hp⟩
    have hsize := size_le q hj hℓ hb hsep
    have hsize' : 4 * (|(q.1 : ℝ)| + |(q.2 : ℝ)|) ≤ n := by
      rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_ofNat, size_eq, Rat.cast_natCast] at hsize
      exact hsize
    exact ⟨⟨mem_coordinates hx (by linarith [abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ)]),
      mem_coordinates hy (by linarith [abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ)])⟩,
      hq,hx,hy,ha,hsize,j,⟨hj,hjn⟩,H,⟨hH,(Nat.le_mul_of_pos_right _ hℓ).trans hb⟩,
      ℓ,⟨hℓ,(Nat.le_mul_of_pos_left _ hH).trans hb⟩,hb,hsep,hp⟩

def evaluate (p : Grid n) (q : ℚ × ℚ) : ℚ :=
  q.1 * ((p.1.1.val : ℚ) / n) + q.2 * ((p.1.2.val : ℚ) / n)

theorem evaluate_eq (hn : 0 < n) (p : Grid n) (q : ℚ × ℚ) :
    (evaluate p q : ℝ) = functional q (direction hn p).val := by
  simp [evaluate, functional_apply, direction]

/-- The lower table entry, executable from the counts and the grid point. -/
def entry (c : Counts n) (p : Grid n) : ℚ :=
  (insert 0 (certified c)).sup' (insert_nonempty _ _) (evaluate p)

theorem entry_eq (hn : 0 < n) (c : {c // c ∈ enumerate n}) (p : Grid n) :
    (entry c.val p : ℝ) = lower (decode hn c) (direction hn p) n := by
  have hz : evaluate p 0 = 0 := by simp [evaluate]
  have hle (q : ℚ × ℚ) (h : q ∈ insert 0 (certified c.val)) :
      (evaluate p q : ℝ) ≤ entry c.val p :=
    Rat.cast_le.mpr (le_sup' (evaluate p) h)
  apply le_antisymm
  · obtain ⟨q, hq, he⟩ := exists_mem_eq_sup' (insert_nonempty 0 (certified c.val)) (evaluate p)
    rw [entry, he]
    rcases mem_insert.mp hq with rfl | h
    · rw [hz, Rat.cast_zero]
      exact lower_nonneg _ _ _
    · rw [evaluate_eq hn]
      exact kept_le_lower _ ((certified_iff hn c _).mp h).2
  · have hzero := hle 0 (mem_insert_self _ _)
    rw [hz, Rat.cast_zero] at hzero
    rcases lower_attained (decode hn c) (direction hn p) n with h | ⟨q, hq, h⟩
    · exact h.trans_le hzero
    rw [← h]
    dsimp only
    rw [← evaluate_eq]
    refine hle q (mem_insert.mpr ?_)
    rcases eq_or_ne q 0 with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ((certified_iff hn c _).mpr ⟨hne,hq⟩)

end ProofAtlas.FPP.Lattice.LowerSearch

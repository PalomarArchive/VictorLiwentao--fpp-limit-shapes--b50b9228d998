module

public import ProofAtlas.FPP.TimeConstant
public import ProofAtlas.FPP.LastVisits
public import ProofAtlas.FPP.Counting
public import Mathlib.Data.Int.Interval

/-! # The finite cell sequences of Section 3 on the actual lattice -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice
open Finset MeasureTheory Filter
open scoped ENNReal

/-- Label of a lattice vertex at cell side length `ℓ`. -/
def cell (ℓ : ℕ) (x : Vertex) : Vertex := (x.1 / ℓ, x.2 / ℓ)

/-- Closed interval of integer offsets, enlarged by `Hℓ` on each side. -/
def window (H ℓ : ℕ) (i x : ℤ) : Prop :=
  i * ℓ - (H : ℤ) * ℓ ≤ x ∧ x < (i + 1) * ℓ + (H : ℤ) * ℓ

def enlarged (H ℓ : ℕ) (i : Vertex) : Set Vertex :=
  {x | window H ℓ i.1 x.1 ∧ window H ℓ i.2 x.2}

abbrev Colors (H : ℕ) := Fin (2*H+3) × Fin (2*H+3)

def tint (H : ℕ) (x : ℤ) : Fin (2*H+3) :=
  ⟨(x % (2 * (H : ℤ) + 3)).toNat, by
    have hh := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * H + 3 by omega)
    omega⟩

def color (H : ℕ) (i : Vertex) : Colors H := (tint H i.1, tint H i.2)

theorem card_colors (H : ℕ) : Fintype.card (Colors H) = (2*H+3)^2 := by
  simp [Colors, sq]

variable {H ℓ : ℕ} {x y i j : Vertex}

theorem cell_pos (hℓ : 0 < ℓ) (x : ℤ) : window 0 ℓ (x / ℓ) x := by
  have hp : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ
  simpa [window] using And.intro (Int.ediv_mul_le x hp.ne') (Int.lt_ediv_add_one_mul_self x hp)

theorem cell_small (hℓ : 0 < ℓ) (he : cell ℓ x = cell ℓ y) :
    radius (x - y) ≤ ℓ := by
  have h (u v : ℤ) (huv : u / ℓ = v / ℓ) : (u-v).natAbs ≤ ℓ := by
    have ha := cell_pos hℓ u
    have hb := cell_pos hℓ v
    simp [window, huv, add_mul] at ha hb
    omega
  exact max_le (h _ _ (congrArg Prod.fst he)) (h _ _ (congrArg Prod.snd he))

theorem near_mem_enlarged (hℓ : 0 < ℓ) (hxy : radius (y-x) ≤ H*ℓ) :
    y ∈ enlarged H ℓ (cell ℓ x) := by
  have h (u v : ℤ) (huv : (v-u).natAbs ≤ H*ℓ) : window H ℓ (u/ℓ) v := by
    have ha := cell_pos hℓ u
    have hd : |v-u| ≤ (H : ℤ) * ℓ := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast huv
    simp [window] at ha ⊢
    obtain ⟨hlo, hhi⟩ := abs_le.mp hd
    omega
  exact ⟨h _ _ (max_le_iff.mp hxy).1, h _ _ (max_le_iff.mp hxy).2⟩

private theorem intersect_window (hℓ : 0 < ℓ) {i j x : ℤ}
    (hi : window H ℓ i x) (hj : window H ℓ j x) :
    i < j + (2 * (H : ℤ) + 3) := by
  have hp : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ
  apply (mul_lt_mul_iff_left₀ hp).mp
  linarith only [hi.1, hj.2, hp]

private theorem eq_of_tint (hℓ : 0 < ℓ) {i j x : ℤ}
    (hi : window H ℓ i x) (hj : window H ℓ j x) (ht : tint H i = tint H j) :
    i = j := by
  let d := 2 * (H : ℤ) + 3
  have hd : 0 < d := by unfold d; omega
  have hev := congrArg Fin.val ht
  change (i % d).toNat = (j % d).toNat at hev
  have hr : i % d = j % d := by
    have := Int.emod_nonneg i hd.ne'
    have := Int.emod_nonneg j hd.ne'
    omega
  have he₁ := Int.emod_add_mul_ediv i d
  have he₂ := Int.emod_add_mul_ediv j d
  have h₁ : i < j + d := intersect_window hℓ hi hj
  have h₂ : j < i + d := intersect_window hℓ hj hi
  rcases lt_trichotomy (i/d) (j/d) with h | h | h
  · have hmul := mul_le_mul_of_nonneg_left (show i/d + 1 ≤ j/d by omega) hd.le
    linarith only [hmul, he₁, he₂, hr, h₂]
  · rw [h, hr] at he₁
    exact he₁.symm.trans he₂
  · have hmul := mul_le_mul_of_nonneg_left (show j/d + 1 ≤ i/d by omega) hd.le
    linarith only [hmul, he₁, he₂, hr, h₁]

/-- Distinct cells of one color have disjoint enlarged vertex windows. -/
theorem enlarged_disjoint (hℓ : 0 < ℓ) (hne : i ≠ j) (hc : color H i = color H j) :
    Disjoint (enlarged H ℓ i) (enlarged H ℓ j) := by
  refine Set.disjoint_left.mpr fun x hi hj => hne (Prod.ext ?_ ?_)
  · exact eq_of_tint hℓ hi.1 hj.1 (congrArg Prod.fst hc)
  · exact eq_of_tint hℓ hi.2 hj.2 (congrArg Prod.snd hc)

/-- Successive indices lie in a box of this many possible increments. -/
def steps (H : ℕ) : Finset Vertex :=
  let S := Icc (-(H : ℤ) - 1) ((H : ℤ) + 1)
  S ×ˢ S

theorem card_steps (H : ℕ) : (steps H).card = Fintype.card (Colors H) := by
  simp only [steps, card_product, Int.card_Icc, card_colors, sq]
  congr 1 <;> omega

theorem cell_step (hℓ : 0 < ℓ) (hxy : radius (y-x) ≤ H*ℓ) :
    cell ℓ y - cell ℓ x ∈ steps H := by
  have hp : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ
  have bound (u v : ℤ) (huv : (v-u).natAbs ≤ H*ℓ) :
      v / ℓ - u / ℓ ∈ Icc (-(H : ℤ) - 1) ((H : ℤ) + 1) := by
    have hd : |v-u| ≤ (H : ℤ) * ℓ := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast huv
    obtain ⟨hlo, hhi⟩ := abs_le.mp hd
    have hu := Int.ediv_mul_le u hp.ne'
    have hv := Int.ediv_mul_le v hp.ne'
    have hu' := Int.lt_ediv_add_one_mul_self u hp
    have hv' := Int.lt_ediv_add_one_mul_self v hp
    rw [mem_Icc]
    constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> linarith
  exact mem_product.mpr ⟨bound _ _ (max_le_iff.mp hxy).1, bound _ _ (max_le_iff.mp hxy).2⟩

/-- All possible sets of starts of a k-step sequence, allowing repeats. -/
def starts (H : ℕ) : ℕ → Vertex → Finset (Finset Vertex)
  | 0, _ => {∅}
  | k+1, i => (steps H).biUnion fun d => (starts H k (i+d)).image (insert i)

theorem starts_count (H k : ℕ) (i : Vertex) :
    (starts H k i).card ≤ Fintype.card (Colors H) ^ k := by
  induction k generalizing i with
  | zero => simp [starts]
  | succ k ih =>
    rw [starts]
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun d _ => card_image_le.trans (ih (i+d)))).trans
    rw [sum_const, card_steps, smul_eq_mul, pow_succ']

theorem starts_size (H k : ℕ) (i : Vertex) :
    ∀ s ∈ starts H k i, s.card ≤ k := by
  induction k generalizing i with
  | zero => simp [starts]
  | succ k ih =>
    intro s hs
    rw [starts, mem_biUnion] at hs
    obtain ⟨d, _, hs⟩ := hs
    obtain ⟨s, hm, rfl⟩ := mem_image.mp hs
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _ _ hm))

theorem retained_mem_starts {J s : ℕ} {l : List ℕ} {c : ℕ → Vertex}
    (h : LastVisits c J s l) (hh : ∀ i < J, c (i+1) - c i ∈ steps H) :
    (l.map c).toFinset ∈ starts H l.length (c s) := by
  induction h with
  | done => simp [starts]
  | @step s i l _ hi he _ _ ih =>
    rw [List.map_cons, List.toFinset_cons, List.length_cons, starts, ← he, mem_biUnion]
    refine ⟨_, hh i hi, mem_image.mpr ⟨_, ?_, rfl⟩⟩
    rwa [add_sub_cancel]

end ProofAtlas.FPP.Lattice

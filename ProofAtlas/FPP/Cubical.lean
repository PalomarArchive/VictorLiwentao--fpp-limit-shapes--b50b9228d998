module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel

/-!
# Cubical cochains for the finite-dimensional intermediate value theorem

A cell consists of a lower lattice corner x and a set S of axes in which
its side length is one. Over ℤ/2 the coboundary adds the upper and lower
faces in every axis. Every codimension-two face occurs twice. The recursive
cochain for a list of vertex labels vanishes whenever one label is constant
on the cell.
-/

@[expose] public section

namespace ProofAtlas.FPP.Cubical
open Finset
variable {ι : Type*} [DecidableEq ι]

abbrev Grid (ι : Type*) := ι → ℕ
abbrev Form (ι : Type*) := Finset ι → Grid ι → ZMod 2

def shift (x : Grid ι) (i : ι) (n : ℕ) : Grid ι :=
  fun j => x j + if j = i then n else 0

@[simp] theorem shift_zero (x : Grid ι) (i : ι) : shift x i 0 = x := by
  funext j
  simp [shift]

theorem shift_comm (x : Grid ι) (i j : ι) (m n : ℕ) :
    shift (shift x i m) j n = shift (shift x j n) i m := by
  funext k
  exact Nat.add_right_comm _ _ _

theorem shift_add (x : Grid ι) (i : ι) (m n : ℕ) :
    shift (shift x i m) i n = shift x i (m+n) := by
  funext k
  by_cases h : k = i <;> simp [shift,h,Nat.add_assoc]

def cell (S : Finset ι) (x y : Grid ι) : Prop :=
  ∀ i, x i ≤ y i ∧ y i ≤ x i + if i ∈ S then 1 else 0

theorem cell.base (S : Finset ι) (x : Grid ι) : cell S x x :=
  fun _ => ⟨le_rfl,Nat.le_add_right _ _⟩

theorem cell.face {S : Finset ι} {x y : Grid ι} {i : ι} (hi : i ∈ S) {n : ℕ} (hn : n ≤ 1)
    (hy : cell (S.erase i) (shift x i n) y) : cell S x y := by
  intro j
  have h := hy j
  by_cases hj : j = i
  · subst j
    simp only [shift, ite_true, notMem_erase, ite_false, Nat.add_zero] at h
    rw [ite_eq_left hi]
    omega
  · simpa [shift,hj] using h

def d (f : Form ι) : Form ι := fun S x =>
  ∑ i ∈ S, (f (S.erase i) (shift x i 1) + f (S.erase i) x)

theorem add_self_zero (a : ZMod 2) : a+a = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel a

theorem d_d (f : Form ι) (S : Finset ι) (x : Grid ι) : d (d f) S x = 0 := by
  let T : Finset (Σ _ : ι, ι) := S.sigma (fun i => S.erase i)
  let t (p : Σ _ : ι, ι) :=
    let g := f ((S.erase p.1).erase p.2)
    g (shift (shift x p.1 1) p.2 1) + g (shift x p.1 1) +
      (g (shift x p.2 1) + g x)
  have h : d (d f) S x = ∑ p ∈ T, t p := by
    unfold T d
    rw [sum_sigma]
    exact sum_congr rfl fun i _ => (sum_add_distrib).symm
  rw [h]
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp only [t]
    rw [erase_right_comm (a := j) (b := i), shift_comm x j i 1 1]
    convert add_self_zero (t ⟨i,j⟩) using 1
    dsimp only [t]
    abel
  · rintro ⟨i,j⟩ hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj,mem_erase.mpr ⟨hne.symm,hi⟩⟩
  · exact fun _ _ => rfl

def count (u : ι → Grid ι → ZMod 2) : List ι → Form ι
  | [] => fun _ _ => 1
  | i::l => d (fun S x => u i x * count u l S x)

variable {u : ι → Grid ι → ZMod 2} {l : List ι} {S : Finset ι} {x : Grid ι} {i : ι}

theorem d_count (u : ι → Grid ι → ZMod 2) (l : List ι) (S : Finset ι) (x : Grid ι) :
    d (count u l) S x = 0 := by
  cases l with
  | nil => exact sum_eq_zero fun _ _ => add_self_zero 1
  | cons _ _ => exact d_d _ _ _

theorem count_zero (hi : i ∈ l) (a : ZMod 2)
    (hc : ∀ y, cell S x y → u i y = a) : count u l S x = 0 := by
  induction l generalizing S x with
  | nil => cases hi
  | cons j l ih =>
    rw [count, d]
    rcases List.mem_cons.mp hi with rfl | hi
    · apply Eq.trans _ (show a * d (count u l) S x = 0 by rw [d_count, mul_zero])
      rw [d, Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hc x (cell.base _ _), hc _ (cell.face hk le_rfl (cell.base _ _)), mul_add]
    · refine sum_eq_zero fun k hk => ?_
      have h₁ := ih (S := S.erase k) (x := shift x k 1) hi
        (fun y hy => hc y (cell.face hk le_rfl hy))
      have h₀ := ih (S := S.erase k) (x := shift x k 0) hi
        (fun y hy => hc y (cell.face hk (Nat.zero_le 1) hy))
      rw [shift_zero] at h₀
      rw [h₀,h₁,mul_zero,mul_zero,add_zero]

end ProofAtlas.FPP.Cubical

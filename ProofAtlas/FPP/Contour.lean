module

public import ProofAtlas.FPP.Detours
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# A directed contour around the forward cluster

The bottom edge of the origin square belongs to the boundary, since the
forward cluster lies in the first quadrant. Following the boundary with
the cluster on the left gives a closed walk with distinct directed edges,
even at a corner where four boundary edges meet. No planar separation
theorem is needed.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set Function
open scoped ENNReal

def contourRate : ℝ≥0∞ := ((32:ℝ≥0∞)⁻¹)^4

inductive GoodReach (g : Vertex → Prop) : Vertex → Prop
  | zero : GoodReach g 0
  | east {x} : GoodReach g x → g x → GoodReach g (x + (1,0))
  | north {x} : GoodReach g x → g x → GoodReach g (x + (0,1))

namespace Contour

/-- True is the eastward outgoing bond, false the northward one. -/
abbrev Signal := Vertex × Bool

def move (b : Bool) : Vertex := if b then (1,0) else (0,1)

inductive Reach (g : Signal → Prop) : Vertex → Prop
  | zero : Reach g 0
  | step {x b} : Reach g x → g (x,b) → Reach g (x + move b)

variable {g : Signal → Prop} {x : Vertex}

theorem site_iff {a : Vertex → Prop} :
    Reach (fun u => a u.1) x ↔ GoodReach a x := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | @step x b _ hx ih =>
      cases b
      · exact ih.north hx
      · exact ih.east hx
  intro h
  induction h with
  | zero => exact .zero
  | east _ hx ih => exact .step (b:=true) ih hx
  | north _ hx ih => exact .step (b:=false) ih hx

theorem nonneg (h : Reach g x) : 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  induction h with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | @step x b _ _ ih =>
    cases b <;> simp only [move, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ↓reduceIte] <;>
      omega

theorem visit (h : Reach g x) (n : ℕ) (hn : n ≤ x.1 + x.2) :
    ∃ y, Reach g y ∧ y.1 + y.2 = n := by
  induction h with
  | zero =>
    exact ⟨0,.zero,by simp at hn ⊢; omega⟩
  | @step x b hx hb ih =>
    by_cases hh : (n : ℤ) ≤ x.1 + x.2
    · exact ih hh
    refine ⟨_,.step hx hb,?_⟩
    cases b <;> simp only [move, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ↓reduceIte]
      at hn ⊢ <;> omega

theorem reach_finite (h : ¬ ∀ n : ℕ, ∃ x, Reach g x ∧ x.1+x.2 = n) :
    {x | Reach g x}.Finite := by
  obtain ⟨n,hn⟩ := not_forall.mp h
  refine ((Set.finite_Icc (0 : ℤ) n).prod (Set.finite_Icc (0 : ℤ) n)).subset ?_
  intro x hx
  have hh := mt (visit hx n) hn
  have hp := nonneg hx
  exact ⟨⟨hp.1, by omega⟩,hp.2,by omega⟩

inductive Side
  | e | n | w | s
  deriving DecidableEq

open Side

instance : Fintype Side := ⟨{e,n,w,s},by intro d; cases d <;> simp⟩

theorem card_side : Fintype.card Side = 4 := by decide

def step : Side → Vertex
  | e => (1,0)
  | n => (0,1)
  | w => (-1,0)
  | s => (0,-1)

def left : Side → Side | e => n | n => w | w => s | s => e
def right : Side → Side | e => s | n => e | w => n | s => w

/-- Identify the lower left corner of a square by its lattice index. -/
def inner (p : Vertex) : Side → Vertex
  | e => p
  | n => (p.1-1,p.2)
  | w => (p.1-1,p.2-1)
  | s => (p.1,p.2-1)

def outer (p : Vertex) : Side → Vertex
  | e => (p.1,p.2-1)
  | n => p
  | w => (p.1-1,p.2)
  | s => (p.1-1,p.2-1)

abbrev Dart := Vertex × Side

def Border (C : Set Vertex) (u : Dart) : Prop :=
  inner u.1 u.2 ∈ C ∧ outer u.1 u.2 ∉ C

variable {C : Set Vertex}

def turn (C : Set Vertex) (p : Vertex) (d : Side) : Side := by
  classical
  exact if inner p d ∉ C then left d else if outer p d ∉ C then d else right d

def prev (C : Set Vertex) (p : Vertex) (d : Side) : Side := by
  classical
  exact if inner p (left d) ∉ C then right d else if outer p (right d) ∉ C then d else left d

def advance (C : Set Vertex) (u : Dart) : Dart :=
  let p := u.1 + step u.2
  (p,turn C p u.2)

def retreat (C : Set Vertex) (u : Dart) : Dart :=
  let b := prev C u.1 u.2
  (u.1 - step b,b)

theorem local_turn {p : Vertex} {d : Side} (h : inner p (left d) ∈ C)
    (k : outer p (right d) ∉ C) :
    Border C (p,turn C p d) ∧ prev C p (turn C p d) = d := by
  unfold turn
  split_ifs <;> cases d <;> simp_all [Border,prev,inner,outer,left,right]

theorem advance_facts {u : Dart} (h : Border C u) :
    Border C (advance C u) ∧ retreat C (advance C u) = u := by
  obtain ⟨⟨a,b⟩,d⟩ := u
  let p := (a,b) + step d
  have h1 : inner p (left d) ∈ C := by
    cases d <;> simpa [Border,p,step,inner,left,sub_eq_add_neg] using h.1
  have h2 : outer p (right d) ∉ C := by
    cases d <;> simpa [Border,p,step,outer,right,sub_eq_add_neg] using h.2
  obtain ⟨hh,hp⟩ := local_turn h1 h2
  refine ⟨hh,?_⟩
  change (p - step (prev C p (turn C p d)),prev C p (turn C p d)) = _
  rw [hp]
  simp [p]

theorem border_finite (h : C.Finite) : {u | Border C u}.Finite := by
  let f : Dart → Dart := fun ⟨p,d⟩ =>
    ((match d with
      | e => p | n => (p.1+1,p.2) | w => (p.1+1,p.2+1) | s => (p.1,p.2+1)),d)
  refine ((h.prod (finite_univ (α:=Side))).image f).subset ?_
  rintro ⟨⟨a,b⟩,d⟩ hu
  refine ⟨⟨inner (a,b) d,d⟩,⟨hu.1,mem_univ _⟩,?_⟩
  cases d <;> simp [f,inner]

variable {m : ℕ}

abbrev Word (m : ℕ) := Fin m → Side

def dir (a : Word m) (i : ℕ) : Side := if h : i < m then a ⟨i,h⟩ else e

def pos (a : Word m) : ℕ → Vertex
  | 0 => 0
  | i+1 => pos a i + step (dir a i)

def dart (a : Word m) (i : ℕ) : Dart := (pos a i, dir a i)

def Circuit (C : Set Vertex) (a : Word m) : Prop :=
  pos a m = 0 ∧ InjOn (dart a) (Iio m) ∧ ∀ i < m, Border C (dart a i)

/-- Following the boundary gives a periodic orbit. Its minimal positive
period ensures the directed edges are distinct. -/
theorem circuit_exists (hC : C.Finite) (h0 : Border C (0,e)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word m, Circuit C a := by
  let B := {u // Border C u}
  let : Finite B := (border_finite hC).to_subtype
  let f : B → B := fun u => ⟨advance C u.val,(advance_facts u.property).1⟩
  have hf : Injective f := by
    intro u v he
    apply Subtype.ext
    have h : advance C u.val = advance C v.val := congrArg Subtype.val he
    exact ((advance_facts u.property).2.symm.trans (congrArg (retreat C) h)).trans
      (advance_facts v.property).2
  let b : B := ⟨(0,e),h0⟩
  let m := minimalPeriod f b
  let a : Word m := fun i => (f^[i.val] b).val.2
  have hd (i : ℕ) (hi : i < m) : dir a i = (f^[i] b).val.2 := by
    simp [dir,hi,a]
  have hp (i : ℕ) (hi : i ≤ m) : pos a i = (f^[i] b).val.1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pos, ih (by omega), hd _ hi, iterate_succ_apply']
      rfl
  have he (i : ℕ) (hi : i < m) : dart a i = (f^[i] b).val := by
    rw [dart,hp _ hi.le,hd _ hi]
  refine ⟨m,minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts b),a,?_,?_,?_⟩
  · rw [hp _ le_rfl,show f^[m] b = b from iterate_minimalPeriod]
  · intro i hi j hj hij
    rw [he i hi,he j hj] at hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=f) (x:=b) hi hj).mp (Subtype.ext hij)
  · intro i hi
    rw [he i hi]
    exact (f^[i] b).property

theorem reach_circuit (h : ¬ ∀ n : ℕ, ∃ x, Reach g x ∧ x.1+x.2 = n) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word m, Circuit {x | Reach g x} a := by
  apply circuit_exists (reach_finite h)
  refine ⟨Reach.zero,fun ht => ?_⟩
  have hneg : 0 ≤ (0:ℤ)-1 := (nonneg ht).2
  omega

end Contour
end ProofAtlas.FPP.Lattice

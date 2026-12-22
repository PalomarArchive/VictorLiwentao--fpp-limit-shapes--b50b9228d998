module

public import ProofAtlas.FPP.EdgeFunction
public import ProofAtlas.FPP.Enumeration

/-!
# Rational step codes for the diagonal construction

The cut positions are strictly decreasing. A pair (p,x) prescribes the
value x on the interval from p, excluded, up to the preceding cut,
included. The last interval starting at zero has value one. Appending
further pairs only changes that last interval.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Exclusion
open Interpolation

abbrev Code := List (ℚ × ℚ)

def reserve : ℚ := 1-(2:ℚ)⁻¹^60

theorem reserve_pos : 0 < reserve := by norm_num [reserve]
theorem reserve_lt_one : reserve < 1 := by norm_num [reserve]

def valid : Code → ℚ → Bool
  | [],u => decide (0 < u ∧ u ≤ 1)
  | (r,x)::P,u => decide (r < u ∧ u ≤ 1 ∧ 1 < x ∧ x ≤ 2) && valid P r

def cut : Code → ℚ → ℚ
  | [],u => u
  | (r,_)::P,_ => cut P r

def mass : Code → ℚ → ℚ → ℚ
  | [],u,y => if 1=y then u else 0
  | (r,x)::P,u,y => (if x=y then u-r else 0) + mass P r y

def vals : Code → Finset ℚ
  | [] => {1}
  | (_,x)::P => insert x (vals P)

def small : Code → ℚ → Bool
  | [],_ => true
  | (_,x)::P,e => decide (x ≤ 1+e) && small P e

noncomputable section
def X : Code → ℝ → ℝ
  | [],_ => 1
  | (r,x)::P,t => if (r:ℝ) < t then x else X P t

variable {P Q : Code} {u r x e : ℚ}

@[simp] theorem valid_nil : valid [] u ↔ 0 < u ∧ u ≤ 1 := by simp [valid]
@[simp] theorem valid_cons :
    valid ((r,x)::P) u ↔ (r < u ∧ u ≤ 1 ∧ 1 < x ∧ x ≤ 2) ∧ valid P r := by simp [valid]

theorem bounds (h : valid P u) :
    0 < cut P u ∧ cut P u ≤ u ∧ u ≤ 1 := by
  induction P generalizing u with
  | nil =>
    exact ⟨(valid_nil.mp h).1,le_rfl,(valid_nil.mp h).2⟩
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    obtain ⟨⟨hr,hu,_⟩,hp⟩ := valid_cons.mp h
    exact ⟨(ih hp).1,(ih hp).2.1.trans hr.le,hu⟩

theorem cut_pos (h : valid P u) : 0 < cut P u :=
  (bounds h).1

theorem cap_pos (h : valid P u) : 0 < u :=
  (cut_pos h).trans_le (bounds h).2.1

theorem valid_append (h : valid P u) (hq : valid Q (cut P u)) : valid (P ++ Q) u := by
  induction P generalizing u with
  | nil => exact hq
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    exact valid_cons.mpr ⟨(valid_cons.mp h).1,ih (valid_cons.mp h).2 hq⟩

theorem cut_append (P Q : Code) (u : ℚ) : cut (P ++ Q) u = cut Q (cut P u) := by
  induction P generalizing u with
  | nil => rfl
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    exact ih r

theorem vals_bound (h : valid P u) (hx : x ∈ vals P) : x ∈ Icc (1:ℚ) 2 := by
  induction P generalizing u with
  | nil => simp only [vals, Finset.mem_singleton] at hx; norm_num [hx]
  | cons a P ih =>
    rcases a with ⟨r,y⟩
    obtain ⟨⟨_,_,hy,hy'⟩,hp⟩ := valid_cons.mp h
    rcases Finset.mem_insert.mp hx with rfl | hm
    · exact ⟨hy.le,hy'⟩
    exact ih hp hm

theorem X_mem (P : Code) (t : ℝ) : ∃ y ∈ vals P, X P t = (y:ℝ) := by
  induction P with
  | nil => exact ⟨1,by simp [vals], by simp [X]⟩
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    rw [X,vals]
    split
    · exact ⟨x,Finset.mem_insert_self ..,rfl⟩
    obtain ⟨y,hy,he⟩ := ih
    exact ⟨y,Finset.mem_insert_of_mem hy,he⟩

@[fun_prop] theorem X_measurable (P : Code) : Measurable (X P) := by
  induction P with
  | nil => exact measurable_const
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    exact Measurable.ite measurableSet_Ioi measurable_const ih

theorem X_bound (h : valid P u) (t : ℝ) : X P t ∈ Icc (1:ℝ) 2 := by
  obtain ⟨y,hy,he⟩ := X_mem P t
  rw [he]
  exact ⟨by exact_mod_cast (vals_bound h hy).1,by exact_mod_cast (vals_bound h hy).2⟩

theorem X_bounded (h : valid P u) : Bounded (X P) :=
  ⟨X_measurable _,fun t => (X_bound h t).1,2,fun t => (X_bound h t).2⟩

theorem X_one (h : valid P u) {t : ℝ} (ht : t ≤ u) :
    X P t = 1 ↔ t ≤ cut P u := by
  induction P generalizing u with
  | nil => simp [X,cut,ht]
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    obtain ⟨⟨_,_,hx,_⟩,hp⟩ := valid_cons.mp h
    rw [X,cut]
    split
    · rename_i hr
      have hh : (cut P r:ℝ) < t := (Rat.cast_le.mpr (bounds hp).2.1).trans_lt hr
      simp [hh.not_ge, (show (1:ℝ) < x by exact_mod_cast hx).ne']
    exact ih hp (by order)

theorem X_append (h : valid P u) (Q : Code) {t : ℝ} (ht : t ≤ u) :
    X (P ++ Q) t = if (cut P u:ℝ) < t then X P t else X Q t := by
  induction P generalizing u with
  | nil => simp [cut,ht.not_gt]
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    have hp := (valid_cons.mp h).2
    simp only [List.cons_append,X,cut]
    by_cases hr : (r:ℝ) < t
    · simp [hr,(Rat.cast_le.mpr (bounds hp).2.1).trans_lt hr]
    rw [ite_eq_right hr,ite_eq_right hr]
    exact ih hp (not_lt.mp hr)

theorem X_small (h : small P e) (he : 0 ≤ e) (t : ℝ) :
    X P t ≤ 1+(e:ℝ) := by
  induction P with
  | nil => simpa [X] using (show (0:ℝ) ≤ e by exact_mod_cast he)
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [X]
    split
    · exact_mod_cast h.1
    exact ih h.2

end
end ProofAtlas.FPP.Exclusion

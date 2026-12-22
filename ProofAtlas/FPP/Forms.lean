module

public import ProofAtlas.FPP.Row
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Explicit rational vectors with support of cardinality at most two

Generate the finite set of vectors for a row before supplying any real
measurements. Repeated coordinates are added, so opposite signs can
cancel without affecting the bound on the support.
-/

@[expose] public section

namespace ProofAtlas.FPP
open Finset

abbrev FormIndex (V : Type) := Option ((Bool × V) × Option (Bool × V))

variable {V : Type} [DecidableEq V]

def spike (i : Bool × V) (a : ℚ) (v : V) : ℚ :=
  if v = i.2 then (if i.1 then a else -a) else 0

def slope (n : ℚ) (L U : V → ℚ) (i : Bool × V) :=
  n * (if i.1 then U i.2 else -L i.2) - 1

def vector (n : ℚ) (L U : V → ℚ) : FormIndex V → V → ℚ
  | none => fun _ => 0
  | some (i, none) => spike i (single n (slope n L U i))
  | some (i, some j) =>
    let p := pair n (slope n L U i) (slope n L U j)
    fun v => spike i p.1 v + spike j p.2 v

variable [Fintype V]

abbrev forms (n : ℚ) (L U : V → ℚ) : Finset (V → ℚ) :=
  univ.image (vector n L U)

theorem forms_nonempty (n : ℚ) (L U : V → ℚ) : (forms n L U).Nonempty :=
  univ_nonempty.image _

theorem forms_sparse {n : ℚ} {L U : V → ℚ} {z : V → ℚ} (hz : z ∈ forms n L U) :
    (univ.filter fun v => z v ≠ 0).card ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hz
  rcases t with _ | ⟨i, _ | j⟩
  · simp [vector]
  · refine (card_le_card (t := {i.2}) ?_).trans (by simp)
    intro v hv
    by_contra h
    simp [vector, spike, show v ≠ i.2 by simpa using h] at hv
  · refine (card_le_card (t := {i.2, j.2}) ?_).trans ?_
    · intro v hv
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact (mem_filter.mp hv).2 (by simp [vector, spike, h.1, h.2])
    · by_cases h : i.2 = j.2 <;> simp [h]

private theorem spike_sum (i : Bool × V) (a : ℚ) (g : V → ℝ) :
    (∑ v, (spike i a v : ℝ) * g v) = (a : ℝ) * (if i.1 then g i.2 else -g i.2) := by
  rw [sum_eq_single i.2]
  · cases i with
    | mk b x => cases b <;> simp [spike]
  · intro v _ h
    simp [spike, h]
  · simp

theorem vector_sum (n : ℚ) (L U : V → ℚ) (g : V → ℝ) (t : FormIndex V) :
    (∑ v, (vector n L U t v : ℝ) * g v) =
      sparseForm n (slope n L U) (fun i => if i.1 then g i.2 else -g i.2) t := by
  rcases t with _ | ⟨i, _ | j⟩
  · simp [vector, sparseForm]
  · exact spike_sum i _ _
  · simp only [vector, Rat.cast_add, add_mul, sum_add_distrib, spike_sum, sparseForm]

theorem rowValue_eq_max (n : ℚ) (L U : V → ℚ) (g : V → ℝ) :
    rowValue n L U g = (forms n L U).sup' (forms_nonempty n L U)
      (fun z => ∑ v, (z v : ℝ) * g v) := by

  rw [sup'_image]
  unfold rowValue sparseValue
  refine sup'_congr _ rfl ?_
  exact fun t _ => (vector_sum n L U g t).symm

end ProofAtlas.FPP

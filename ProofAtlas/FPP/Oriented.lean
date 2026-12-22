module

public import ProofAtlas.FPP.TwoPoint
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-! # The truncated right edge of oriented percolation
Time is the sum of the coordinates. Each open forward step increases
time by one. We retain the first Cartesian coordinate as an integer
position, so the signed speed coordinate at time n is twice the position
minus n. The starting set is the entire left half-line at time zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

def time (x : Vertex) : ℤ := x.1 + x.2

inductive Reach (w : Environment) (x : Vertex) : Vertex → Prop
  | refl : Reach w x x
  | step {y z : Vertex} (h : Reach w x y) (hd : taxicab y z = 1)
      (ht : time z = time y + 1) (ho : w s(y,z) = 1) : Reach w x z

variable {x y z : Vertex} {w v : Environment} {n B : ℕ}

theorem Reach.coordinates (h : Reach w x y) : x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  induction h with
  | refl => exact ⟨le_rfl,le_rfl⟩
  | step h hd ht ho ih =>
    unfold taxicab at hd
    unfold time at ht
    omega

theorem Reach.time_le (h : Reach w x y) : time x ≤ time y :=
  add_le_add h.coordinates.1 h.coordinates.2

theorem Reach.trans (h : Reach w x y) (g : Reach w y z) : Reach w x z := by
  induction g with
  | refl => exact h
  | step _ hd ht ho ih => exact ih.step hd ht ho

theorem Reach.shifted (h : Reach w x y) (a : Vertex) : Reach (shift a w) (x-a) (y-a) := by
  induction h with
  | refl => exact Reach.refl
  | @step y z h hd ht ho ih =>
    apply ih.step
    · simp only [taxicab,Prod.fst_sub,Prod.snd_sub] at hd ⊢
      omega
    · simp only [time,Prod.fst_sub,Prod.snd_sub] at ht ⊢
      omega
    · change w s(a+(y-a),a+(z-a)) = 1
      simpa using ho

theorem Reach.witness (h : Reach w x y) :
    ∃ S : Finset Bond, (∀ e ∈ S, w e = 1) ∧
      ∀ u : Environment, (∀ e ∈ S, u e = 1) → Reach u x y := by
  induction h with
  | refl => exact ⟨∅,by simp,fun _ _ ↦ .refl⟩
  | @step y z _ hd ht ho ih =>
    obtain ⟨S,hS,hp⟩ := ih
    refine ⟨insert s(y,z) S,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ho
      exact hS _ he
    · exact fun u hu ↦ (hp u (fun e he ↦ hu e (Finset.mem_insert_of_mem he))).step hd ht
        (hu _ (Finset.mem_insert_self ..))

theorem reach_measurable (x y : Vertex) : MeasurableSet {w | Reach w x y} := by
  let P (S : Finset Bond) := ∀ u : Environment, (∀ e ∈ S, u e = 1) → Reach u x y
  rw [show {w | Reach w x y} = ⋃ S : Finset Bond, ⋃ _ : P S,
      ⋂ e ∈ S, {w : Environment | w e = 1} by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
    constructor
    · intro h
      obtain ⟨S,hS,hp⟩ := h.witness
      exact ⟨S,hp,hS⟩
    · rintro ⟨S,hp,hS⟩
      exact hp _ hS]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurable_pi_apply _ (measurableSet_singleton _)

def endpoints (n : ℕ) (w : Environment) : Set ℤ :=
  {r | ∃ x y, time x = 0 ∧ x.1 ≤ 0 ∧ Reach w x y ∧ time y = n ∧ y.1 = r}

theorem endpoints_le {r : ℤ} (h : r ∈ endpoints n w) : r ≤ n := by
  obtain ⟨x,y,hx,hx',h,hy,rfl⟩ := h
  have hc := h.coordinates
  unfold time at hx hy
  omega

def right (n B : ℕ) (w : Environment) : ℤ :=
  sSup (insert (-(B : ℤ)) (endpoints n w))

def rightScore (n B : ℕ) (w : Environment) : ℝ := 2 * (right n B w : ℝ) - n

theorem right_bound (n B : ℕ) (w : Environment) :
    IsGreatest (insert (-(B : ℤ)) (endpoints n w)) (right n B w) := by
  have hb : BddAbove (insert (-(B : ℤ)) (endpoints n w)) :=
    ⟨n, fun r h ↦ h.elim (by rintro rfl; omega) endpoints_le⟩
  exact ⟨Int.csSup_mem (insert_nonempty ..) hb, fun _ h ↦ le_csSup hb h⟩

theorem right_floor (n B : ℕ) (w : Environment) : -(B : ℤ) ≤ right n B w :=
  (right_bound ..).2 (mem_insert ..)

theorem right_le (n B : ℕ) (w : Environment) : right n B w ≤ n := by
  rcases (right_bound n B w).1 with h | h
  · omega
  exact endpoints_le h

theorem right_attained (n B : ℕ) (w : Environment) :
    right n B w = -(B : ℤ) ∨ ∃ x y, time x = 0 ∧ x.1 ≤ 0 ∧ Reach w x y ∧
      time y = n ∧ y.1 = right n B w := (right_bound n B w).1

theorem reach_le_right (B : ℕ) (h : Reach w x y) (hx : time x = 0) (hx' : x.1 ≤ 0)
    (hy : time y = n) : y.1 ≤ right n B w :=
  (right_bound ..).2 (Or.inr ⟨x,y,hx,hx',h,hy,rfl⟩)


theorem le_right_measurable (n B : ℕ) (a : ℤ) :
    MeasurableSet {w | a ≤ right n B w} := by
  rcases le_or_gt a (-(B : ℤ)) with ha | ha
  · rw [show {w | a ≤ right n B w} = univ from eq_univ_of_forall
      fun w ↦ ha.trans (right_floor ..)]
    exact MeasurableSet.univ
  let P (x y : Vertex) := time x = 0 ∧ x.1 ≤ 0 ∧ time y = n ∧ a ≤ y.1
  rw [show {w | a ≤ right n B w} = ⋃ x, ⋃ y, ⋃ _ : P x y, {w | Reach w x y} by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro hw
      rcases right_attained n B w with h | ⟨x,y,hx,hx',h,hy,hy'⟩
      · omega
      exact ⟨x,y,⟨hx,hx',hy,hy' ▸ hw⟩,h⟩
    · rintro ⟨x,y,⟨hx,hx',hy,hy'⟩,h⟩
      exact hy'.trans (reach_le_right B h hx hx' hy)]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ reach_measurable ..

@[fun_prop] theorem right_measurable (n B : ℕ) : Measurable (right n B) := by
  intro A _
  rw [show right n B ⁻¹' A = ⋃ a ∈ A, {w | a ≤ right n B w} ∩ {w | a+1 ≤ right n B w}ᶜ by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_compl_iff]
    constructor
    · intro h
      exact ⟨_,h,le_rfl,by omega⟩
    · rintro ⟨a,ha,h₁,h₂⟩
      rwa [show right n B w = a by omega]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (le_right_measurable ..).inter (le_right_measurable ..).compl

@[fun_prop] theorem rightScore_measurable (n B : ℕ) : Measurable (rightScore n B) := by
  unfold rightScore
  fun_prop

theorem rightScore_abs (n B : ℕ) (w : Environment) :
    |rightScore n B w| ≤ 2 * (B : ℝ) + n := by
  have h₁ : -(B : ℝ) ≤ (right n B w : ℝ) := by exact_mod_cast right_floor n B w
  have h₂ : (right n B w : ℝ) ≤ n := by exact_mod_cast right_le n B w
  unfold rightScore
  rw [abs_le]
  constructor <;> linarith

theorem rightScore_integrable (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) :
    Integrable (rightScore n B) (field ν) := by
  exact Integrable.mono' (integrable_const (2 * (B : ℝ) + n))
    (rightScore_measurable n B).aestronglyMeasurable
    (ae_of_all _ (fun w ↦ by rw [Real.norm_eq_abs]; exact rightScore_abs ..))

/-- The two unbounded half-space sets of coordinates used to separate time strips. -/
def future (n : ℕ) : Set Bond := {e | ∀ x ∈ e, (n : ℤ) ≤ time x}
def strip (n : ℕ) : Set Bond := future 0 \ future n

theorem Reach.agree (h : Reach w x y) (hx : 0 ≤ time x) (hy : time y ≤ n)
    (he : EqOn w v (strip n)) : Reach v x y := by
  induction h with
  | refl => exact Reach.refl
  | @step y z h hd ht ho ih =>
    have hxy := h.time_le
    have hs : s(y,z) ∈ strip n := by
      constructor
      · intro a ha
        rcases Sym2.mem_iff.mp ha with rfl | rfl <;> omega
      · intro hh
        have := hh y (Sym2.mem_mk_left _ _)
        omega
    exact (ih (by omega)).step hd ht ((he hs).symm.trans ho)

theorem right_congr {n : ℕ} (B : ℕ) (h : EqOn w v (strip n)) :
    right n B w = right n B v := by
  have hle (r s : Environment) (he : EqOn r s (strip n)) : right n B r ≤ right n B s := by
    rcases right_attained n B r with ha | ⟨x,y,hx,hx',hr,hy,hy'⟩
    · rw [ha]
      exact right_floor ..
    rw [← hy']
    exact reach_le_right B (hr.agree hx.ge hy.le he) hx hx' hy
  exact le_antisymm (hle _ _ h) (hle _ _ h.symm)

end Oriented

end ProofAtlas.FPP.Lattice

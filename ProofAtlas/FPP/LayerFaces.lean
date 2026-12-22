module

public import ProofAtlas.FPP.LayerPlan

/-!
# Opposite face estimates for all finite-law observations

The coordinates are h, the jump heights, and the negatives of their
activation thresholds. All output coordinates have the same orientation.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Layers
open MeasureTheory Set
open scoped NNReal ENNReal

variable {j : ℕ} {S : Slot j → ℝ} {ε σ : ℝ≥0}

abbrev Input (j : ℕ) := Slot j → ℝ

def base (x : Input j) := (x none).toNNReal

def size (x : Input j) (i : Fin j) := (x (odd i)).toNNReal

def prob (x : Input j) (i : Fin j) := (-x (even i)).toNNReal

theorem base_continuous : Continuous (base (j := j)) :=
  continuous_real_toNNReal.comp (continuous_apply _)

theorem size_continuous : Continuous (size (j := j)) :=
  continuous_pi fun _ => continuous_real_toNNReal.comp (continuous_apply _)

theorem prob_continuous : Continuous (prob (j := j)) :=
  continuous_pi fun _ => continuous_real_toNNReal.comp (continuous_apply _).neg

def samples (S : Slot j → ℝ) (x : Input j) (i : Slot j) :=
  lawTime (law (base x) (size x) (prob x)) (diamondPoint (S i))

def samplesNoisy (S : Slot j → ℝ) (σ : ℝ≥0) (x : Input j) (i : Slot j) :=
  if h : 0 < σ then lawTime (noisy (base x) (size x) (prob x) h) (diamondPoint (S i))
  else samples S x i

theorem sample_comparison (S : Slot j → ℝ) (hσ : 0 < σ) (x : Input j) (i : Slot j) :
    samples S x i ≤ samplesNoisy S σ x i ∧
      samplesNoisy S σ x i ≤ (1+(σ:ℝ))*samples S x i := by
  rw [samplesNoisy,dite_eq_left hσ]
  exact noisy_time _ _ _ hσ _

namespace Plan

variable (D : Plan S ε)

def lo : Input j
  | none => 0
  | some (.inl i) => D.l i
  | some (.inr i) => -(D.Q i : ℝ)

def hi : Input j
  | none => D.H
  | some (.inl i) => D.u i
  | some (.inr i) => -(D.P i : ℝ)

def left : Input j
  | none => 1
  | some (.inl i) => 1 + (D.l i:ℝ) + D.H + tail D.u i
  | some (.inr i) => 1 + (D.H:ℝ) + tail D.u i

def right : Input j
  | none => 1 + (D.H:ℝ)
  | some (.inl i) => 1 + excess (S (odd i)) (D.Q i) * D.u i
  | some (.inr i) => 1 + excess (S (even i)) (D.P i) * D.l i

theorem input_gap (i : Slot j) : D.lo i < D.hi i := by
  rcases i with _ | (i | i)
  · exact NNReal.coe_pos.mpr D.H_pos
  · exact NNReal.coe_lt_coe.mpr (D.lt_u i)
  · exact neg_lt_neg (NNReal.coe_lt_coe.mpr ((D.p_even i).trans (D.q_even i)))

theorem output_gap (i : Slot j) : D.left i < D.right i := by
  rcases i with _ | (i | i)
  · exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr D.H_pos)
  · simp only [left,right]
    linarith [D.odd_gap i]
  · simp only [left,right]
    linarith [D.even_gap i]

variable {x : Input j}

theorem base_le (hx : x ∈ Icc D.lo D.hi) : base x ≤ D.H :=
  Real.toNNReal_le_iff_le_coe.mpr (hx.2 none)

theorem size_le (hx : x ∈ Icc D.lo D.hi) : size x ≤ D.u :=
  fun i => Real.toNNReal_le_iff_le_coe.mpr (hx.2 (odd i))

theorem size_ge (hx : x ∈ Icc D.lo D.hi) : D.l ≤ size x := by
  intro i
  exact (NNReal.coe_le_coe.mp ((show (D.l i:ℝ) ≤ x (odd i) from hx.1 (odd i)).trans
    (Real.le_coe_toNNReal _)))

theorem prob_le (hx : x ∈ Icc D.lo D.hi) : prob x ≤ D.Q :=
  fun i => Real.toNNReal_le_iff_le_coe.mpr (neg_le.mp (hx.1 (even i)))

theorem prob_ge (hx : x ∈ Icc D.lo D.hi) : D.P ≤ prob x := by
  intro i
  have h : x (even i) ≤ -(D.P i:ℝ) := hx.2 _
  exact NNReal.coe_le_coe.mp ((le_neg_of_le_neg h).trans (Real.le_coe_toNNReal _))

theorem cap_le (hx : x ∈ Icc D.lo D.hi) : cap (base x) (size x) ≤ cap D.H D.u :=
  add_le_add (add_le_add le_rfl (D.base_le hx)) (Finset.sum_le_sum fun i _ => D.size_le hx i)

theorem cap_le_two (hx : x ∈ Icc D.lo D.hi) : cap (base x) (size x) ≤ 2 := by
  refine (D.cap_le hx).trans ?_
  rw [cap,add_assoc,show (2:ℝ≥0) = 1+1 by norm_num]
  exact add_le_add le_rfl D.small.le

theorem u_le_one (i : Fin j) : D.u i ≤ 1 :=
  ((Finset.single_le_sum (f := D.u) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
    le_add_self).trans D.small.le

theorem final_coord (hx : x ∈ Icc D.lo D.hi) : samples S x none = 1 + (base x:ℝ) :=
  time_last (D.ordered.mem _) (D.cap_le_two hx) (fun i => (D.p_last i).le.trans (D.prob_ge hx i))

theorem lower_face (x : Input j) (hx : x ∈ Icc D.lo D.hi) (i : Slot j) (he : x i = D.lo i) :
    samples S x i ≤ D.left i := by
  rcases i with _ | (i | i)
  · rw [D.final_coord hx,base,he,lo,left]
    simp
  · have hi : size x i = D.l i := by
      change x (odd i) = (D.l i:ℝ) at he
      rw [size,he,Real.toNNReal_coe]
    exact odd_upper (D.ordered.mem _) (D.cap_le_two hx) (D.base_le hx) (D.size_le hx)
      hi.le (fun r hr => (D.p_next r i hr).le.trans (D.prob_ge hx r))
  · have hi : prob x i = D.Q i := by
      change x (even i) = -(D.Q i:ℝ) at he
      rw [prob,he,neg_neg,Real.toNNReal_coe]
    apply even_upper (i := i) (D.ordered.mem _) (D.cap_le_two hx) (D.base_le hx) (D.size_le hx)
    intro r hr
    rcases hr.eq_or_lt with rfl | h
    · rw [hi]
      exact (D.q_even r).le
    exact ((D.ordered.pair i).trans (D.p_next r i h)).le.trans (D.prob_ge hx r)

theorem upper_face (x : Input j) (hx : x ∈ Icc D.lo D.hi) (i : Slot j) (he : x i = D.hi i) :
    D.right i ≤ samples S x i := by
  rcases i with _ | (i | i)
  · rw [D.final_coord hx,base,he,hi,right,Real.toNNReal_coe]
  · have hi : size x i = D.u i := by
      change x (odd i) = (D.u i:ℝ) at he
      rw [size,he,Real.toNNReal_coe]
    exact jump_lower _ i (D.ordered.mem _) (D.prob_le hx i) hi.ge (D.u_le_one i)
  · have hi : prob x i = D.P i := by
      change x (even i) = -(D.P i:ℝ) at he
      rw [prob,he,neg_neg,Real.toNNReal_coe]
    exact jump_lower _ i (D.ordered.mem _) hi.le (D.size_ge hx i) ((D.lt_u i).le.trans (D.u_le_one i))

theorem continuous_samples : ContinuousOn (samples S) (Icc D.lo D.hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_pi fun i => continuous_time (base_continuous.comp continuous_subtype_val)
    (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
    (M := 2) (by norm_num) (fun z => D.cap_le_two z.property) (diamondPoint (S i))

theorem continuous_noisy_samples (hσ : 0 < σ) : ContinuousOn (samplesNoisy S σ) (Icc D.lo D.hi) := by
  unfold samplesNoisy
  simp only [dite_eq_left hσ]
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_pi fun i => continuous_noisy_time hσ (base_continuous.comp continuous_subtype_val)
    (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
    (M := 2) (by norm_num) (fun z => D.cap_le_two z.property) (diamondPoint (S i))

end Plan
end ProofAtlas.FPP.Lattice.Layers

module

public import ProofAtlas.FPP.ExplicitLower
public import ProofAtlas.FPP.BoxCertificate
public import ProofAtlas.FPP.Diagonal

/-! # The rational box of three gauges, with prescribed smoothing scale -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

open Layers

def triple (a b c : ℝ) : Input 1
  | none => c
  | some (.inl _) => a
  | some (.inr _) => b

def directions : Input 1 := triple 1 interiorSpeed 0

def left : Input 1 := triple ((2:ℝ)⁻¹^80) (-(Q:ℝ)) 0
def right : Input 1 := triple (1/4) (-(P:ℝ)) ((2:ℝ)⁻¹^108)
def low : Input 1 := triple (1 + (2:ℝ)⁻¹^78) (1 + (2:ℝ)⁻¹^106) (1 + (2:ℝ)⁻¹^110)
def high : Input 1 := triple (1 + (2:ℝ)⁻¹^76) (1 + (2:ℝ)⁻¹^102) (1 + (2:ℝ)⁻¹^109)
def noise : ℝ≥0 := (2:ℝ≥0)⁻¹^112

theorem noise_pos : 0 < noise := by unfold noise; positivity

theorem orderPQ : 0 < P ∧ P < Q ∧ Q < 1 := by
  have h₁ : (2:ℝ≥0)⁻¹^60 ≤ 1 := pow_le_one₀ zero_le (by norm_num)
  have h₂ : (2:ℝ≥0)⁻¹^9 ≤ 1 := pow_le_one₀ zero_le (by norm_num)
  simp only [← NNReal.coe_lt_coe,P,Q,NNReal.coe_sub h₁,NNReal.coe_sub h₂]
  norm_num

theorem left_lt_right (i : Slot 1) : left i < right i := by
  rcases i with _ | (i|i)
  · norm_num [left,right,triple]
  · norm_num [left,right,triple]
  exact neg_lt_neg (NNReal.coe_lt_coe.mpr orderPQ.2.1)

variable {x : Input 1}

theorem cap_control (hx : x ∈ Icc left right) :
    Layers.cap (Layers.base x) (size x) + noise ≤ 2 := by
  apply le_trans (add_le_add (cap_mono hx.2) le_rfl)
  rw [← NNReal.coe_le_coe]
  norm_num [Layers.cap,Layers.base,size,right,triple,odd,noise,Real.coe_toNNReal]

theorem cap_bound (hx : x ∈ Icc left right) :
    Layers.cap (Layers.base x) (size x) ≤ 2 :=
  le_self_add.trans (cap_control hx)

theorem P_lower (hx : x ∈ Icc left right) (i : Fin 1) : P ≤ prob x i := by
  have h : prob right i = P := by simp [prob,right,even,triple]
  exact h.ge.trans (prob_anti hx.2 i)

theorem Q_upper (hx : x ∈ Icc left right) (i : Fin 1) : prob x i ≤ Q := by
  have h : prob left i = Q := by simp [prob,left,even,triple]
  exact (prob_anti hx.1 i).trans_eq h

theorem h_upper (hx : x ∈ Icc left right) : (Layers.base x : ℝ) ≤ (2:ℝ)⁻¹^108 := by
  refine (NNReal.coe_le_coe.mpr (base_mono hx.2)).trans_eq ?_
  norm_num [Layers.base,right,triple,Real.coe_toNNReal]

theorem t_lower (hx : x ∈ Icc left right) :
    (2:ℝ≥0)⁻¹^80 ≤ size x 0 := by
  refine le_trans ?_ (size_mono hx.1 _)
  rw [← NNReal.coe_le_coe]
  norm_num [size,left,odd,triple,Real.coe_toNNReal]

def margin : Input 1 := triple (1 + (2:ℝ)⁻¹^74) (1 + (2:ℝ)⁻¹^100) (1 + (2:ℝ)⁻¹^108)

theorem upper_margin (hx : x ∈ Icc left right) (i : Slot 1) (hi : x i = right i) :
    margin i ≤ samples directions x i := by
  rcases i with _ | (i|i)
  · refine le_trans ?_ (base_lower (Layers.base x) (size x) (prob x)
      (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1))
    norm_num [margin,triple,Layers.base,hi,right,Real.coe_toNNReal]
  · have ht : (1:ℝ≥0)/4 ≤ size x i := by
      rw [← NNReal.coe_le_coe]
      norm_num [size,odd,hi,right,triple,Real.coe_toNNReal]
    refine le_trans ?_ (jump_lower (Layers.base x) i
      (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) (Q_upper hx i) ht (by rw [← NNReal.coe_le_coe]; norm_num))
    change 1 + (2:ℝ)⁻¹^74 ≤ 1 + Layers.excess 1 Q * (↑((1:ℝ≥0)/4):ℝ)
    unfold Layers.excess
    norm_num
    linarith [axis_excess]
  · have hp : prob x i ≤ P := by simp [prob,even,hi,right,triple]
    have ht : (2:ℝ≥0)⁻¹^80 ≤ size x i := by
      simpa only [Subsingleton.elim i 0] using t_lower hx
    refine le_trans ?_ (jump_lower (Layers.base x) i
      (by norm_num [interiorSpeed] : interiorSpeed ∈ Icc (0:ℝ) 1)
      hp ht (pow_le_one₀ zero_le (by norm_num)))
    change 1 + (2:ℝ)⁻¹^100 ≤ 1 + Layers.excess interiorSpeed P * (↑((2:ℝ≥0)⁻¹^80):ℝ)
    unfold Layers.excess
    norm_num
    linarith [near_excess]

theorem upper_face (hx : x ∈ Icc left right) (i : Slot 1) (hi : x i = right i) :
    high i ≤ samples directions x i := by
  refine le_trans ?_ (upper_margin hx i hi)
  rcases i with _ | (i|i) <;> norm_num [high,margin,triple]

theorem diagonal_formula (hx : x ∈ Icc left right) :
    samples directions x none = 1 + (Layers.base x : ℝ) := by
  have hp : contactThreshold 0 ≤ P :=
    (twoPoint_contact_iff (by norm_num) _).mp Oriented.example_diagonal_contact
  exact time_last (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1) (cap_bound hx)
    (fun i => hp.trans (P_lower hx i))

theorem middle_formula (hx : x ∈ Icc left right) (i : Fin 1)
    (hi : x (even i) = left (even i)) :
    samples directions x (even i) = 1 + (Layers.base x : ℝ) := by
  have hs : interiorSpeed ∈ Icc (0:ℝ) 1 := by norm_num [interiorSpeed]
  have hp : contactThreshold interiorSpeed ≤ Q :=
    (twoPoint_contact_iff hs _).mp Oriented.example_near_axis_contact
  refine time_last hs (cap_bound hx) fun j => hp.trans_eq ?_
  rw [Subsingleton.elim j i,prob,hi]
  simp [left,even,triple]

theorem axis_small (hx : x ∈ Icc left right) (i : Fin 1)
    (hi : x (odd i) = left (odd i)) :
    samples directions x (odd i) ≤ 1 + (2:ℝ)⁻¹^108 + (2:ℝ)⁻¹^80 := by
  refine (time_upper (p := prob x)
    (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) (cap_bound hx) (le_refl _) (T := size x)
    (fun _ => Or.inl le_rfl)).trans ?_
  have ht : (size x 0 : ℝ) = (2:ℝ)⁻¹^80 := by
    rw [Subsingleton.elim (0:Fin 1) i,size,hi]
    norm_num [left,odd,triple,Real.coe_toNNReal]
  simp only [Layers.cap,Fin.sum_univ_one,NNReal.coe_add,NNReal.coe_one,ht]
  linarith [h_upper hx]

theorem lower_face (hx : x ∈ Icc left right) (i : Slot 1) (hi : x i = left i) :
    (1+(noise:ℝ)) * samples directions x i ≤ low i := by
  rcases i with _ | (i|i)
  · rw [diagonal_formula hx]
    norm_num [Layers.base,hi,left,noise,low,triple]
  · exact (mul_le_mul_of_nonneg_left (axis_small hx i hi) (by positivity)).trans
      (by norm_num [low,noise,triple])
  · rw [show some (Sum.inr i) = even i from rfl, middle_formula hx i hi]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h_upper hx)) (by positivity)).trans
      (by norm_num [low,even,noise,triple])

theorem box_inputs {y : Input 1} (hy : y ∈ Icc low high) :
    (∃ x ∈ Icc left right, samples directions x = y) ∧
    (∃ x ∈ Icc left right, samplesNoisy directions noise x = y) := by
  have hc : ContinuousOn (samples directions) (Icc left right) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i => continuous_time (base_continuous.comp continuous_subtype_val)
      (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
      (M := 2) (by norm_num) (fun z => cap_bound z.property) (diamondPoint (directions i))
  have hn : ContinuousOn (samplesNoisy directions noise) (Icc left right) := by
    unfold samplesNoisy
    simp only [dite_eq_left noise_pos]
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i => continuous_noisy_time noise_pos
      (base_continuous.comp continuous_subtype_val)
      (size_continuous.comp continuous_subtype_val) (prob_continuous.comp continuous_subtype_val)
      (M := 2) (by norm_num) (fun z => cap_bound z.property) (diamondPoint (directions i))
  constructor
  · refine box_targets left_lt_right hc ?_ (fun _ hx => upper_face hx) hy
    intro x hx i hi
    have h := sample_comparison directions noise_pos x i
    exact h.1.trans (h.2.trans (lower_face hx i hi))
  refine box_targets left_lt_right hn ?_ ?_ hy
  · exact fun x hx i hi => (sample_comparison directions noise_pos x i).2.trans
      (lower_face hx i hi)
  exact fun x hx i hi => (upper_face hx i hi).trans (sample_comparison directions noise_pos x i).1

def inputLaw (u : Input 1) : AdmissibleLaw := law (Layers.base u) (size u) (prob u)

def inputSmooth (u : Input 1) : AdmissibleLaw :=
  noisy (Layers.base u) (size u) (prob u) noise_pos

theorem explicit_masses (hx : x ∈ Icc left right) (r : ℝ≥0) :
    (inputLaw x).val {r} =
      if r = 1 + Layers.base x then prob x 0
      else if r = 1 + Layers.base x + size x 0 then 1 - prob x 0 else 0 := by
  let p := prob x 0
  have hp : p ≤ 1 := (Q_upper hx 0).trans orderPQ.2.2.le
  have ht : 1 + Layers.base x ≠ 1 + Layers.base x + size x 0 :=
    (lt_add_of_pos_right _ (lt_of_lt_of_le (by positivity) (t_lower hx))).ne
  let X := value (Layers.base x) (size x) (prob x)
  have he : (inputLaw x).val.toMeasure {r} = Rounding.uniform {u | X u = r} :=
    ((hasLaw_value (Layers.base x) (size x) (prob x)).measure_eq
      (p := fun y => y = r) (measurableSet_singleton _)).symm
  have hs (u : ℝ) : X u = if u ≤ (p : ℝ) then 1 + Layers.base x
      else 1 + Layers.base x + size x 0 := by
    simp [X,value,jump,p,← ite_not (prob x 0 < u)]
    split <;> simp
  simp only [ProbabilityMeasure.coeFn_def,he]
  split_ifs with h h'
  · rw [show {u | X u = r} = Iic (p:ℝ) by
      ext u
      by_cases hu : u ≤ (p:ℝ) <;> simp [hs,hu,h,ht.symm],Rounding.uniform_le hp,ENNReal.toNNReal_coe]
  · rw [show {u | X u = r} = (Iic (p:ℝ))ᶜ by
      ext u
      simp [hs,h',ht],
      prob_compl_eq_one_sub measurableSet_Iic,Rounding.uniform_le hp,ENNReal.toNNReal_sub
        (by finiteness),ENNReal.toNNReal_one,ENNReal.toNNReal_coe]
  · rw [show {u | X u = r} = ∅ by
      ext u; by_cases hu : u ≤ (p:ℝ) <;> simp [hs,hu,Ne.symm h,Ne.symm h'],
      measure_empty,ENNReal.toNNReal_zero]

theorem masses_nontrivial (hx : x ∈ Icc left right) :
    0 < (inputLaw x).val {1 + Layers.base x} ∧
    0 < (inputLaw x).val {1 + Layers.base x + size x 0} ∧
    1 + Layers.base x < 1 + Layers.base x + size x 0 := by
  have ht := lt_add_of_pos_right (1 + Layers.base x)
    (lt_of_lt_of_le (by positivity) (t_lower hx))
  simp only [explicit_masses hx,ht.ne', ↓reduceIte]
  exact ⟨orderPQ.1.trans_le (P_lower hx _),tsub_pos_of_lt
    ((Q_upper hx _).trans_lt orderPQ.2.2),ht⟩

def realizes (ν : AdmissibleLaw) (a b c : ℝ) : Prop :=
  lawTime ν (1,0) - 1 = a ∧
  lawTime ν (1 - 1/(2^20),1/(2^20)) - 1 = b ∧
  lawTime ν (1/2,1/2) - 1 = c

theorem realizes_of_eq {ν : AdmissibleLaw} {a b c : ℝ}
    (h : ∀ i, lawTime ν (diamondPoint (directions i)) = triple (1+a) (1+b) (1+c) i) :
    realizes ν a b c := by
  have h₁ := h (odd 0)
  have h₂ := h (even 0)
  have h₃ := h none
  norm_num [directions,odd,even,triple,diamondPoint,interiorSpeed] at h₁ h₂ h₃
  norm_num [realizes]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Every triple of independent excesses in the manuscript's three
intervals is attained by a law with two distinct atoms in [1,2] and
by a smooth law supported there. -/
theorem explicit_box {a b c : ℝ}
    (ha : a ∈ Icc ((2:ℝ)⁻¹^78) ((2:ℝ)⁻¹^76))
    (hb : b ∈ Icc ((2:ℝ)⁻¹^106) ((2:ℝ)⁻¹^102))
    (hc : c ∈ Icc ((2:ℝ)⁻¹^110) ((2:ℝ)⁻¹^109)) :
    (∃ x ∈ Icc left right, FewAtoms (inputLaw x).val 2 ∧
      (∀ᵐ t ∂(inputLaw x).val.toMeasure, t ∈ Icc 1 2) ∧ realizes (inputLaw x) a b c) ∧
    (∃ x ∈ Icc left right, SmoothDensity (inputSmooth x).val 2 ∧ realizes (inputSmooth x) a b c) := by
  have hy : triple (1+a) (1+b) (1+c) ∈ Icc low high := by
    constructor
    · intro i
      rcases i with _ | (i|i)
      · exact add_le_add le_rfl hc.1
      · exact add_le_add le_rfl ha.1
      exact add_le_add le_rfl hb.1
    intro i
    rcases i with _ | (i|i)
    · exact add_le_add le_rfl hc.2
    · exact add_le_add le_rfl ha.2
    exact add_le_add le_rfl hb.2
  obtain ⟨⟨x,hx,he⟩,⟨y,hy,he'⟩⟩ := box_inputs hy
  constructor
  · refine ⟨x,hx,few_atoms _ _ _,?_,realizes_of_eq (fun i => congrFun he i)⟩
    filter_upwards [law_mem (Layers.base x) (size x) (prob x)] with t ht
    exact ⟨ht.1,ht.2.trans (cap_bound hx)⟩
  refine ⟨y,hy,(noisy_smooth _ _ _ noise_pos).mono (cap_control hy),realizes_of_eq fun i => ?_⟩
  simpa only [samplesNoisy,dite_eq_left noise_pos,inputSmooth] using congrFun he' i

end Examples

end ProofAtlas.FPP.Lattice

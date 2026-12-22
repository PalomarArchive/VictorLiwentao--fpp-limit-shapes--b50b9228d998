module

public import ProofAtlas.FPP.SprinkleLaw

/-!
# Mean gain from an extra starting site

Condition on a past event A. A future half-line shifted by r has a
translated rightmost endpoint, clipped at zero. In the expectation the
discrete difference of clipping at shifts r+1 and r is a probability.
The same future law occurs in both terms by translation invariance.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented.Sprinkling

variable {p q : ℝ≥0} {n t : ℕ} {r : ℤ} {A : Set Environment}

def next (q : ℝ≥0) (n t : ℕ) (r j : ℤ) : Set Environment :=
  {w | right (n-(t+1)) n (shift (base (t+1) r) (sample q w)) = j}

theorem next_local (q : ℝ≥0) (n t : ℕ) (r j : ℤ) :
    localEvent (future (t+1)) (next q n t r j) := by
  have hu := atRight_local (n-(t+1)) n j
  have hv := shift_local ⟨hu.1,fun w v h => hu.2 w v (h.mono sdiff_subset)⟩ (t+1) r
  refine ⟨hv.1.preimage (sample_measurable q), fun w v h hw =>
    hv.2 (sample q w) (sample q v) ?_ hw⟩
  exact fun _ he => congrArg (coin q) (h he)

theorem next_mass (hq : q ≤ 1) (n t : ℕ) (r j : ℤ) :
    (field urn).real (next q n t r j) = (field (twoPoint q).val).real
      (atRight (n-(t+1)) n j) := by
  have hm := (atRight_local (n-(t+1)) n j).1
  have hp := shift_measurePreserving (twoPoint q).val (base (t+1) r)
  exact ((sample_law hq).measureReal_eq (p := fun w =>
    shift (base (t+1) r) w ∈ atRight (n-(t+1)) n j) (hm.preimage hp.measurable)).trans
    (hp.hasLaw.measureReal_eq (p := fun w => w ∈ atRight (n-(t+1)) n j) hm)

theorem decouple (hq : q ≤ 1) (hA : localEvent (future (t+1))ᶜ A) (n : ℕ)
    (r : ℤ) (f : ℤ → ℝ) :
    Integrable (A.indicator (fun w => f (endPos q n t r w))) (field urn) ∧
    (∫ w, A.indicator (fun v => f (endPos q n t r v)) w ∂field urn) =
      (field urn).real A * ∑ j ∈ positions (n-(t+1)) n,
        (field (twoPoint q).val).real (atRight (n-(t+1)) n j) * f (max 0 (r+j)) := by
  let F (j : ℤ) := (A ∩ next q n t r j).indicator (fun _ => f (max 0 (r+j)))
  have hF (j : ℤ) : Integrable (F j) (field urn) :=
    (integrable_const _).indicator (hA.1.inter (next_local ..).1)
  have he : A.indicator (fun w => f (endPos q n t r w)) =
      fun w => ∑ j ∈ positions (n-(t+1)) n, F j w := by
    funext w
    let j := right (n-(t+1)) n (shift (base (t+1) r) (sample q w))
    rw [Finset.sum_eq_single_of_mem j (right_mem ..)]
    · by_cases hw : w ∈ A
      · exact (indicator_of_mem hw _).trans
          (indicator_of_mem (show w ∈ A ∩ next q n t r j from ⟨hw,rfl⟩) (fun _ => f (max 0 (r+j)))).symm
      exact (indicator_of_notMem hw _).trans (indicator_of_notMem
        (show w ∉ A ∩ next q n t r j from fun h => hw h.1) _).symm
    intro i _ hi
    exact indicator_of_notMem (show w ∉ A ∩ next q n t r i from fun h => hi (Eq.symm h.2)) _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hF i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hF i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [integral_indicator_const _ (hA.1.inter (next_local ..).1),
    localEvent.mul urn hA (next_local ..) disjoint_compl_left, next_mass hq, smul_eq_mul, mul_assoc]

def success (q : ℝ≥0) (n t : ℕ) (r : ℤ) (w : Environment) : ℝ :=
  if 0 < endPos q n t (r+1) w then 1 else 0

def gain (q : ℝ≥0) (n t : ℕ) (r : ℤ) (w : Environment) : ℝ :=
  (endPos q n t (r+1) w : ℝ) - endPos q n t r w

def chance (q : ℝ≥0) (n t : ℕ) (r : ℤ) : ℝ :=
  ∑ j ∈ positions (n-(t+1)) n,
    (field (twoPoint q).val).real (atRight (n-(t+1)) n j) *
      (if 0 < max 0 (r+1+j) then 1 else 0)

theorem success_integral (hq : q ≤ 1) (hA : localEvent (future (t+1))ᶜ A) (n : ℕ) (r : ℤ) :
    Integrable (A.indicator (success q n t r)) (field urn) ∧
    (∫ w, A.indicator (success q n t r) w ∂field urn) = (field urn).real A * chance q n t r :=
  decouple hq hA n (r+1) (fun j => if 0 < j then 1 else 0)

theorem gain_integral (hq : q ≤ 1) (hA : localEvent (future (t+1))ᶜ A) (n : ℕ) (r : ℤ) :
    Integrable (A.indicator (gain q n t r)) (field urn) ∧
    (∫ w, A.indicator (gain q n t r) w ∂field urn) = (field urn).real A * chance q n t r := by
  obtain ⟨ha,he⟩ := decouple hq hA n (r+1) (fun j => (j:ℝ))
  obtain ⟨hb,hf⟩ := decouple hq hA n r (fun j => (j:ℝ))
  have eq : A.indicator (gain q n t r) =
      A.indicator (fun w => (endPos q n t (r+1) w : ℝ)) -
      A.indicator (fun w => (endPos q n t r w : ℝ)) := by
    ext w
    by_cases h : w ∈ A <;> simp [h,gain]
  rw [eq]
  refine ⟨ha.sub hb, ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub ha hb, he, hf, ← mul_sub, ← Finset.sum_sub_distrib, chance]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub]
  congr 1
  split
  · norm_cast
    omega
  norm_cast
  omega

theorem gate_past (p : ℝ≥0) (n t : ℕ) (r : ℤ) :
    localEvent (future (t+1))ᶜ (gate p n t r) :=
  by
    refine ⟨(gate_local ..).1, fun w v h => (gate_local p n t r).2 w v (h.mono ?_)⟩
    intro e he hf
    exact he.2 fun x hx => (Int.ofNat_le.mpr (Nat.le_succ t)).trans (hf x hx)

theorem slot_gate_past (p q : ℝ≥0) (n t : ℕ) (r : ℤ) :
    localEvent (future (t+1))ᶜ (gate p n t r ∩ slot p q t r) := by
  have he : edge t r ∉ future (t+1) := by
    intro h
    have := h (base t r) (Sym2.mem_mk_left ..)
    simp at this
  exact ⟨(gate_local ..).1.inter (slot_local ..).1, fun w v h hw =>
    ⟨(gate_past ..).2 w v h hw.1, (slot_local ..).2 w v
      (h.mono (singleton_subset_iff.mpr he)) hw.2⟩⟩

theorem slot_gate_mass (h : p ≤ q) (hq : q ≤ 1) (n t : ℕ) (r : ℤ) :
    (field urn).real (gate p n t r ∩ slot p q t r) =
      (field urn).real (gate p n t r) * ((q:ℝ)-p) := by
  rw [localEvent.mul urn (gate_local ..) (slot_local ..),slot_mass h hq]
  apply disjoint_singleton_right.mpr
  intro he
  apply he.2
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp

end ProofAtlas.FPP.Lattice.Oriented.Sprinkling

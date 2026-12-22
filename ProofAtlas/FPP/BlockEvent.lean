module

public import ProofAtlas.FPP.Oriented
public import ProofAtlas.FPP.Cluster

/-! # Time strips for paths with a bounded excess
For each perfect strip the advancing half-line is bounded by a translated
copy of the truncated right edge. Imperfect strips are charged a positive
integer budget and given their deterministic maximum advancement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

def base (n : ℕ) (r : ℤ) : Vertex := (r,n-r)

@[simp] theorem time_base (n : ℕ) (r : ℤ) : time (base n r) = n := by simp [base,time]

def positions (n B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) n

theorem right_mem (n B : ℕ) (w : Environment) : right n B w ∈ positions n B :=
  Finset.mem_Icc.mpr ⟨right_floor ..,right_le ..⟩

def atRight (n B : ℕ) (r : ℤ) : Set Environment := {w | right n B w = r}

theorem atRight_local (n B : ℕ) (r : ℤ) : localEvent (strip n) (atRight n B r) :=
  ⟨(right_measurable n B) (measurableSet_singleton _),
    fun _ _ h hw ↦ (right_congr B h).symm.trans hw⟩

theorem shift_local {E : Set Environment} (hE : localEvent (future 0) E)
    (n : ℕ) (r : ℤ) : localEvent (future n) (shift (base n r) ⁻¹' E) := by
  refine ⟨hE.1.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), ?_⟩
  intro w v h hv
  refine hE.2 _ _ ?_ hv
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h₁ := he x (Sym2.mem_mk_left _ _)
    have h₂ := he y (Sym2.mem_mk_right _ _)
    change w s(base n r + x,base n r + y) = v s(base n r + x,base n r + y)
    apply h
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
      simp only [time,base,Prod.fst_add,Prod.snd_add] at h₁ h₂ ⊢ <;> omega

def fast (n B : ℕ) : ℕ → ℕ → ℤ → Set Environment
  | 0,k,q => {_w | q ≤ k}
  | m+1,k,q =>
    (⋃ r ∈ positions n B, atRight n B r ∩
      shift (base n r) ⁻¹' fast n B m k (q-r)) ∪
    (⋃ e ∈ Finset.Icc 1 k, shift (base n (n+e)) ⁻¹' fast n B m (k-e) (q-(n+e)))

theorem fast_local (n B m k : ℕ) (q : ℤ) : localEvent (future 0) (fast n B m k q) := by
  have hs : future n ⊆ future 0 := fun _ he x hx ↦
    le_trans (by simp : ((0 : ℕ) : ℤ) ≤ n) (he x hx)
  induction m generalizing k q with
  | zero =>
    by_cases h : q ≤ k <;> simp [fast,h,localEvent]
  | succ m ih =>
    rw [fast]
    constructor
    · exact (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
        (atRight_local ..).1.inter (shift_local (ih _ _) _ _).1).union
        (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ (shift_local (ih _ _) _ _).1)
    · intro w v h hw
      have h' := h.mono hs
      rcases hw with ha | hb
      · obtain ⟨r, hr, h₁, h₂⟩ := mem_iUnion₂.mp ha
        exact Or.inl (mem_biUnion hr ⟨(atRight_local ..).2 _ _ (h.mono sdiff_subset) h₁,
          (shift_local (ih _ _) _ _).2 _ _ h' h₂⟩)
      obtain ⟨e, he, he'⟩ := mem_iUnion₂.mp hb
      exact Or.inr (mem_biUnion he ((shift_local (ih _ _) _ _).2 _ _ h' he'))

def prob (ν : ProbabilityMeasure ℝ≥0) (n B m k : ℕ) (q : ℤ) :=
  (field ν).real (fast n B m k q)

theorem fast_step (ν : ProbabilityMeasure ℝ≥0) (n B m k : ℕ) (q : ℤ) :
    prob ν n B (m+1) k q ≤
      ∑ r ∈ positions n B, (field ν).real (atRight n B r) * prob ν n B m k (q-r) +
      ∑ e ∈ Finset.Icc 1 k, prob ν n B m (k-e) (q-(n+e)) := by
  have hp (j s : ℕ) (d r : ℤ) :
      (field ν).real (shift (base n r) ⁻¹' fast n B j s d) = prob ν n B j s d := by
    rw [Measure.real, (shift_measurePreserving ν _).measure_preimage
      (fast_local ..).1.nullMeasurableSet]
    rfl
  rw [prob,fast]
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · apply (measureReal_biUnion_finset_le (positions n B) _).trans
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [localEvent.mul ν (atRight_local ..) (shift_local (fast_local ..) _ _) Set.disjoint_sdiff_left,
      hp]
  · apply (measureReal_biUnion_finset_le (Finset.Icc 1 k) _).trans
    exact Finset.sum_le_sum fun _ _ ↦ (hp ..).le

end Oriented

end ProofAtlas.FPP.Lattice

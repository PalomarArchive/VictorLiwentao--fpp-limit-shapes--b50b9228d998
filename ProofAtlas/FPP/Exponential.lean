module

public import ProofAtlas.FPP.Cluster

/-!
# Exponential escape bounds from a finite set

Expose the cluster of the origin inside K. On a long open path, use
the last edge leaving that cluster. Its continuation depends only on
unexposed bonds. Ignoring the open state of the exit itself suffices
when the unweighted flux is less than one.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Explore

open MeasureTheory Set
open scoped NNReal ENNReal

variable {w : Environment} {U C : Set Vertex} {x y z : Vertex} {K : Finset Vertex}

theorem link_shift (h : Link U w y z) : Link univ (shift y w) 0 (z-y) := by
  obtain ⟨l,p,hp⟩ := h
  induction p with
  | stay => rw [sub_self]; exact Link.refl (mem_univ _)
  | @snoc u v l p _ hadj ih =>
    refine (ih (fun _ he => hp _ (List.mem_cons_of_mem _ he))).snoc (mem_univ _) ?_ ?_
    · simp only [taxicab, Prod.fst_sub, Prod.snd_sub] at hadj ⊢
      omega
    · have h : shift y w s(u-y,v-y) = w s(y+(u-y),y+(v-y)) := rfl
      rw [h, add_sub_cancel, add_sub_cancel]
      exact hp _ List.mem_cons_self

/-- The last crossing out of an arbitrary set on an open walk. -/
theorem last_exit (hx : x ∈ C) (hz : z ∉ C) (h : Link univ w x z) :
    ∃ a ∈ C, ∃ b ∉ C, taxicab a b = 1 ∧ w s(a,b) = 0 ∧ Link Cᶜ w b z := by
  obtain ⟨l,p,hp⟩ := h
  induction p with
  | stay => exact (hz hx).elim
  | @snoc u v l p _ hadj ih =>
    have hu := hp _ List.mem_cons_self
    by_cases huc : u ∈ C
    · exact ⟨u,huc,v,hz,hadj,hu,Link.refl hz⟩
    obtain ⟨a,ha,b,hb,hab,ho,hl⟩ := ih huc (fun _ he => hp _ (List.mem_cons_of_mem _ he))
    exact ⟨a,ha,b,hb,hab,ho,hl.snoc hz hadj hu⟩

/-- A long open continuation avoiding C. -/
def beyond (C : Set Vertex) (y : Vertex) (n : ℕ) : Set Environment :=
  {w | ∃ z, n < radius (z-y) ∧ Link Cᶜ w y z}

theorem beyond_local (C : Set Vertex) (y : Vertex) (n : ℕ) :
    localEvent (bondsIn Cᶜ) (beyond C y n) := by
  constructor
  · rw [show beyond C y n = ⋃ z, ⋃ _ : n < radius (z-y), connected Cᶜ y z by
      ext w; simp [beyond,connected]]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => link_measurable ..
  · rintro w v he ⟨z,hz,h⟩
    exact ⟨z,hz,(connected_local Cᶜ y z).2 _ _ he h⟩

theorem beyond_le (ν : ProbabilityMeasure ℝ≥0) (C : Set Vertex) (y : Vertex) (n : ℕ) :
    (field ν).real (beyond C y n) ≤ (field ν).real (escape n) := by
  rw [← (shift_measurePreserving ν y).measureReal_preimage (escape_measurable n).nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨z,hz,h⟩
  exact ⟨_,hz,link_shift h⟩

def candidates (K : Finset Vertex) (x : Vertex) : Finset (Set Vertex) :=
  (K.finite_toSet.powerset.sep (fun C => x ∈ C)).toFinset

@[simp] theorem mem_candidates : C ∈ candidates K x ↔ C ⊆ (K : Set Vertex) ∧ x ∈ C := by
  simp [candidates]

def via (K : Finset Vertex) (p : Vertex × Vertex) (n : ℕ) : Set Environment :=
  ⋃ C ∈ candidates K p.1, explored K {0} C ∩ beyond C p.2 n

theorem via_le (ν : ProbabilityMeasure ℝ≥0) (K : Finset Vertex) (p : Vertex × Vertex) (n : ℕ) :
    (field ν).real (via K p n) ≤
      (field ν).real (connected K 0 p.1) * (field ν).real (escape n) := by
  let E := explored (K : Set Vertex) {0}
  have hd : (↑(candidates K p.1) : Set (Set Vertex)).PairwiseDisjoint E := by
    intro C _ D _ hCD
    exact Set.disjoint_left.mpr fun w hw hw' => hCD
      ((show cluster K {0} w = C from hw).symm.trans hw')
  have he : (⋃ C ∈ candidates K p.1, E C) ⊆ connected K 0 p.1 := by
    intro w hw
    obtain ⟨C,hC,h⟩ := Set.mem_iUnion₂.mp hw
    have hc := (mem_candidates.mp hC).2
    rw [← show cluster K {0} w = C from h] at hc
    obtain ⟨x,hx,hl⟩ := hc
    obtain rfl : x = 0 := hx
    exact hl
  have hh := measureReal_mono (μ := field ν) he
  rw [measureReal_biUnion_finset hd (fun _ _ => explored_measurable ..)] at hh
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh measureReal_nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [localEvent.mul ν (explored_local K {0} C) (beyond_local C p.2 n) (touched_disjoint K C)]
  exact mul_le_mul_of_nonneg_left (beyond_le _ _ _ _) measureReal_nonneg

theorem escape_subset_via (hK : (0 : Vertex) ∈ K) (n : ℕ) :
    escape (n + (K.sup radius + 1)) ⊆ ⋃ p ∈ exits K, via K p n := by
  rintro w ⟨z,hz,h⟩
  let C := cluster (K : Set Vertex) {0} w
  have hC : C ⊆ (K : Set Vertex) := cluster_subset _ _ _
  have h0 : (0 : Vertex) ∈ C := cluster_self (S := {0}) hK (Set.mem_singleton _) w
  have hzc : z ∉ C := fun hh => by
    have hle : radius z ≤ K.sup radius := Finset.le_sup (f := radius) (hC hh)
    omega
  obtain ⟨x,hx,y,hy,hadj,ho,hl⟩ := last_exit h0 hzc h
  have hxy : (x,y) ∈ exits K :=
    mem_exits.mpr ⟨hC hx, fun h' => hy (cluster_extend hx h' hadj ho), hadj⟩
  have hle : radius y ≤ K.sup radius + 1 :=
    mem_ball.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).2
  have hr : n < radius (z-y) := by
    simp only [radius, Prod.fst_sub, Prod.snd_sub] at hle hz ⊢
    omega
  exact Set.mem_iUnion₂.mpr ⟨(x,y),hxy,Set.mem_iUnion₂.mpr
    ⟨C,mem_candidates.mpr ⟨hC,hx⟩,rfl,z,hr,hl⟩⟩

theorem escape_step (ν : ProbabilityMeasure ℝ≥0) (hK : (0 : Vertex) ∈ K) (n : ℕ) :
    (field ν).real (escape (n + (K.sup radius + 1))) ≤ flux ν K * (field ν).real (escape n) := by
  refine (measureReal_mono (escape_subset_via hK n) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [flux, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => via_le ν K p n

theorem escape_decay (ν : ProbabilityMeasure ℝ≥0) {K : Finset Vertex}
    (hK : (0 : Vertex) ∈ K) (_hf : flux ν K < 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, (field ν).real (escape (L*k)) ≤ (flux ν K)^k := by
  refine ⟨K.sup radius+1, Nat.succ_pos _, fun k => ?_⟩
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ']
    exact (escape_step ν hK _).trans (mul_le_mul_of_nonneg_left ih (flux_nonneg _ _))

end ProofAtlas.FPP.Lattice.Explore

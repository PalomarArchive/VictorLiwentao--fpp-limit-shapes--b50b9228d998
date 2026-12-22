module

public import ProofAtlas.FPP.Percolation

/-! # Exploring zero-cost clusters
For an arbitrary seed set, the event that a given set is the explored
cluster is measurable using only edges of the domain touching the
exploration. This leaves the complementary internal bonds independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {U S C : Set Vertex} {w v : Environment} {x y z : Vertex}

theorem localEvent.mul {E F : Set Environment} {A B : Set Bond}
    (ν : ProbabilityMeasure ℝ≥0) (hE : localEvent A E) (hF : localEvent B F)
    (hd : Disjoint A B) :
    (field ν).real (E ∩ F) = (field ν).real E * (field ν).real F := by
  obtain ⟨P, hP, heP⟩ := hE.factor
  obtain ⟨Q, hQ, heQ⟩ := hF.factor
  rw [heP, heQ]
  simp only [Measure.real, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal (((field_indep ν).indepFun_set _ _ hd
      (fun i ↦ measurable_pi_apply i)).measure_inter_preimage_eq_mul P Q hP hQ)

def connected (U : Set Vertex) (x y : Vertex) : Set Environment :=
  {w | Link U w x y}

theorem connected_local (U : Set Vertex) (x y : Vertex) :
    localEvent (bondsIn U) (connected U x y) :=
  ⟨link_measurable U x y, fun _ _ he h ↦ Link.mono h Subset.rfl
    (fun _ he' hx ↦ (he he').symm.trans hx)⟩

namespace Explore

/-- Vertices connected inside U to at least one vertex of S. -/
def cluster (U S : Set Vertex) (w : Environment) : Set Vertex :=
  {y | ∃ x ∈ S, Link U w x y}

theorem cluster_subset (U S : Set Vertex) (w : Environment) : cluster U S w ⊆ U := by
  rintro y ⟨_,_,h⟩
  exact h.finish

theorem cluster_self (hx : x ∈ U) (hs : x ∈ S) (w : Environment) :
    x ∈ cluster U S w := ⟨x,hs,Link.refl hx⟩

theorem cluster_extend (hx : x ∈ cluster U S w) (hy : y ∈ U) (hadj : taxicab x y = 1)
    (ho : w s(x,y) = 0) : y ∈ cluster U S w := by
  obtain ⟨a,ha,h⟩ := hx
  exact ⟨a,ha,h.snoc hy hadj ho⟩

theorem cluster_measurable (U S : Set Vertex) (x : Vertex) :
    MeasurableSet {w | x ∈ cluster U S w} := by
  rw [show {w | x ∈ cluster U S w} = ⋃ z ∈ S, connected U z x by
    ext w; simp [cluster,connected]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ link_measurable ..

/-- Exact cluster event. -/
def explored (U S C : Set Vertex) : Set Environment := {w | cluster U S w = C}

theorem explored_measurable (U S C : Set Vertex) : MeasurableSet (explored U S C) := by
  rw [show explored U S C =
      (⋂ x ∈ C, {w | x ∈ cluster U S w}) ∩ (⋂ x ∈ Cᶜ, {w | x ∈ cluster U S w}ᶜ) by
    ext w
    simp only [explored, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ⟨fun h ↦ by simp [h], fun ⟨h,h'⟩ ↦ Subset.antisymm
      (fun x hx ↦ by_contra fun hxc ↦ h' x hxc hx) (fun x ↦ h x)⟩]
  exact MeasurableSet.inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    cluster_measurable ..) (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    (cluster_measurable ..).compl)

def touched (U C : Set Vertex) := bondsIn U \ bondsIn Cᶜ

theorem touched_mem (hx : x ∈ U) (hy : y ∈ U) (hc : x ∈ C) : s(x,y) ∈ touched U C := by
  refine ⟨⟨x,hx,y,hy,rfl⟩, ?_⟩
  rintro ⟨a,ha,b,hb,h⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ha hc
  · exact hb hc

theorem touched_disjoint (U C : Set Vertex) : Disjoint (touched U C) (bondsIn Cᶜ) :=
  Set.disjoint_sdiff_left

theorem transfer (hw : w ∈ explored U S C) (h : EqOn w v (touched U C)) :
    cluster U S v = C := by
  change cluster U S w = C at hw
  subst C
  apply Subset.antisymm
  · rintro y ⟨x,hx,l,p,hp⟩
    induction p with
    | stay hx' => exact cluster_self hx' hx w
    | snoc p hy hadj ih =>
      have hprev := ih (fun _ he ↦ hp _ (List.mem_cons_of_mem _ he))
      exact cluster_extend hprev hy hadj
        ((h (touched_mem p.finish hy hprev)).trans (hp _ List.mem_cons_self))
  · rintro y ⟨x,hx,l,p,hp⟩
    refine ⟨x,hx,l,p,?_⟩
    induction p with
    | stay hx' => simp
    | @snoc u y l p hy hadj ih =>
      have hprev : ∀ e ∈ l, w e = 0 := fun _ he ↦ hp _ (List.mem_cons_of_mem _ he)
      have hu : u ∈ cluster U S w := ⟨x,hx,l,p,hprev⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (h (touched_mem p.finish hy hu)).symm.trans (hp _ List.mem_cons_self)
      exact ih hprev _ he

theorem explored_local (U S C : Set Vertex) :
    localEvent (touched U C) (explored U S C) :=
  ⟨explored_measurable .., fun _ _ he hw ↦ transfer hw he⟩

/-- Escape from the sup ball of radius n. -/
def escape (n : ℕ) : Set Environment :=
  {w | ∃ z, n < radius z ∧ Link univ w 0 z}

theorem escape_measurable (n : ℕ) : MeasurableSet (escape n) := by
  rw [show escape n = ⋃ z, ⋃ _ : n < radius z, connected univ 0 z by
    ext w; simp [escape,connected]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ link_measurable ..

def ball (n : ℕ) : Finset Vertex :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

@[simp] theorem mem_ball {n : ℕ} : x ∈ ball n ↔ radius x ≤ n := by
  simp only [ball, Finset.mem_product, Finset.mem_Icc, radius]
  omega

/-- Oriented edges leaving K, always pointing outwards. -/
def exits (K : Finset Vertex) : Finset (Vertex × Vertex) :=
  (K ×ˢ ball (K.sup radius + 1)).filter fun p ↦ p.2 ∉ K ∧ taxicab p.1 p.2 = 1

theorem mem_exits {K : Finset Vertex} {p : Vertex × Vertex} :
    p ∈ exits K ↔ p.1 ∈ K ∧ p.2 ∉ K ∧ taxicab p.1 p.2 = 1 := by
  simp only [exits, Finset.mem_filter, Finset.mem_product, mem_ball]
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,?_⟩,h.2⟩⟩
  have h₁ := Finset.le_sup (f := radius) h.1
  have h₂ := h.2.2
  unfold taxicab at h₂
  simp only [radius] at h₁ ⊢
  omega

/-- A variant of the finite-size criterion using the unweighted expected
number of potential exit bonds. -/
def flux (ν : ProbabilityMeasure ℝ≥0) (K : Finset Vertex) : ℝ :=
  ∑ p ∈ exits K, (field ν).real (connected (K : Set Vertex) 0 p.1)

theorem flux_nonneg (ν : ProbabilityMeasure ℝ≥0) (K : Finset Vertex) :
    0 ≤ flux ν K := by
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

end Explore

end ProofAtlas.FPP.Lattice

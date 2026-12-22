module

public import ProofAtlas.FPP.Crossing
public import ProofAtlas.FPP.Detours

/-! # Executable finite path search, including zero-cost cycles

Backtracking deletes the last vertex at every extension. Stopping when
the two endpoints coincide keeps the search finite and handles zero
edge times. Truncating a walk on first reaching the destination proves
that this restricted list contains a minimizer whenever a walk exists.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal
namespace ProofAtlas.FPP.Lattice

variable {x y z : Vertex} {V : Finset Vertex} {l : List Bond}

def search : ℕ → Finset Vertex → Vertex → Vertex → Finset (List Bond)
  | 0, _, _, _ => ∅
  | d+1, V, x, y =>
    if y ∉ V then ∅
    else if x = y then {[]}
    else V.biUnion fun z =>
      if taxicab z y = 1 then (search d (V.erase y) x z).image (List.cons s(z,y))
      else ∅

def paths (V : Finset Vertex) (x y : Vertex) := search V.card V x y

def edgeList (V : Finset Vertex) : Finset Bond :=
  ((V ×ˢ V).filter fun a ↦ taxicab a.1 a.2 = 1).image (fun p ↦ s(p.1,p.2))

theorem mem_edgeList {e : Bond} : e ∈ edgeList V ↔
    ∃ x ∈ V, ∃ y ∈ V, taxicab x y = 1 ∧ s(x,y) = e := by
  simp [edgeList, and_assoc, and_left_comm, and_comm, exists_and_left]

theorem Route.enlarge {U W : Set Vertex} (h : Route U x y l) (hU : U ⊆ W) :
    Route W x y l := by
  induction h with
  | stay hx => exact Route.stay (hU hx)
  | snoc p hy hadj ih => exact ih.snoc (hU hy) hadj

theorem Route.mem_edgeList (h : Route (V : Set Vertex) x y l) : ∀ e ∈ l, e ∈ edgeList V := by
  induction h with
  | stay => simp
  | @snoc t z l p hz hadj ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Lattice.mem_edgeList.mpr ⟨t, p.finish, z, hz, hadj, rfl⟩
    exact ih e he

theorem search_route {d : ℕ} (h : l ∈ search d V x y) : Route (V : Set Vertex) x y l := by
  induction d generalizing V y l with
  | zero => simp [search] at h
  | succ d ih =>
    rw [search] at h
    by_cases hy : y ∈ V
    swap
    · simp [hy] at h
    rw [ite_eq_right (not_not.mpr hy)] at h
    by_cases hxy : x = y
    · rw [ite_eq_left hxy] at h
      rw [Finset.mem_singleton.mp h, hxy]
      exact Route.stay hy
    rw [ite_eq_right hxy] at h
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    split_ifs at hz with hadj
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
      exact ((ih hl).enlarge (Finset.coe_subset.mpr (Finset.erase_subset _ _))).snoc
        hy hadj
    · simp at hz

theorem paths_route (h : l ∈ paths V x y) : Route (V : Set Vertex) x y l := search_route h

/-- The first arrival at a specified vertex either never occurs or
occurs along an edge from a prefix avoiding that vertex. -/
theorem Route.first_arrival (h : Route (V : Set Vertex) x z l) (hxy : x ≠ y)
    (w : Bond → ℝ≥0) :
    Route (↑(V.erase y) : Set Vertex) x z l ∨
      ∃ t p, Route (↑(V.erase y) : Set Vertex) x t p ∧ taxicab t y = 1 ∧
        w s(t,y) + (p.map w).sum ≤ (l.map w).sum := by
  induction h with
  | stay hx => exact Or.inl (Route.stay (Finset.mem_erase.mpr ⟨hxy, hx⟩))
  | @snoc t z l p hz hadj ih =>
    rcases ih with h | ⟨u, r, hr, hu, hc⟩
    · by_cases hzy : z = y
      · subst z
        exact Or.inr ⟨t,l,h,hadj,by simp⟩
      · exact Or.inl (h.snoc (Finset.mem_erase.mpr ⟨hzy,hz⟩) hadj)
    exact Or.inr ⟨u,r,hr,hu, hc.trans (by simp)⟩

theorem search_dominates {d : ℕ} (hd : V.card ≤ d) (h : Route (V : Set Vertex) x y l)
    (w : Bond → ℝ≥0) : ∃ r ∈ search d V x y, (r.map w).sum ≤ (l.map w).sum := by
  induction d generalizing V y l with
  | zero =>
    have hp := Finset.card_pos.mpr (show V.Nonempty from ⟨_,h.finish⟩)
    omega
  | succ d ih =>
    have hy : y ∈ V := h.finish
    rw [search, ite_eq_right (not_not.mpr hy)]
    split_ifs with hxy
    · exact ⟨[],Finset.mem_singleton_self _,by simp⟩
    rcases h.first_arrival hxy w with he | ⟨z, p, hp, hadj, hcost⟩
    · exact False.elim ((Finset.notMem_erase _ _) he.finish)
    obtain ⟨r,hr,hc⟩ := ih (V := V.erase y) (by rw [Finset.card_erase_of_mem hy]; omega) hp
    refine ⟨s(z,y)::r, Finset.mem_biUnion.mpr ⟨z, Finset.mem_of_mem_erase hp.finish, ?_⟩, ?_⟩
    · rw [ite_eq_left hadj]
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    · rw [List.map_cons, List.sum_cons]
      exact (add_le_add_right hc _).trans hcost

theorem paths_dominates (h : Route (V : Set Vertex) x y l) (w : Bond → ℝ≥0) :
    ∃ r ∈ paths V x y, (r.map w).sum ≤ (l.map w).sum :=
  search_dominates le_rfl h w

theorem paths_cheap (V : Finset Vertex) (x y : Vertex) (B : ℝ) (w : Bond → ℝ≥0) :
    w ∈ cheap (V : Set Vertex) x y B ↔ ∃ l ∈ paths V x y, ((l.map w).sum : ℝ) ≤ B := by
  constructor
  · rintro ⟨l,hl,hc⟩
    obtain ⟨r,hr,hrc⟩ := paths_dominates hl w
    exact ⟨r,hr,(NNReal.coe_le_coe.mpr hrc).trans hc⟩
  · rintro ⟨r,hr,hc⟩
    exact ⟨r,paths_route hr,hc⟩

/-- All coordinates used by the induced restriction in `bondsIn`. -/
def allPairs (V : Finset Vertex) : Finset Bond := (V ×ˢ V).image (fun p ↦ s(p.1, p.2))

theorem allPairs_coe (V : Finset Vertex) : (allPairs V : Set Bond) = bondsIn (V : Set Vertex) := by
  ext e
  simp [allPairs, bondsIn, and_assoc, exists_and_left]

end ProofAtlas.FPP.Lattice

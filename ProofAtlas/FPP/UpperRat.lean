module

public import ProofAtlas.FPP.LocalSum

/-! # Executable rational upper entries

From a level, multiplicity vector and direction, enumerate the finite
tests, rational edge assignments and simple paths. The value agrees
exactly with the upper test defined using expectations.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
namespace Rounding

variable {b n : ℕ} {x y z : Vertex} {l : List Bond} {w : Bond → ℝ≥0}

def square (b : ℕ) : Finset Vertex :=
  Finset.Icc (-(b : ℤ)) b ×ˢ Finset.Icc (-(b : ℤ)) b

theorem mem_square : x ∈ square b ↔ radius x ≤ b := by
  simp only [square, Finset.mem_product, Finset.mem_Icc, radius]
  omega

theorem square_edges (b : ℕ) : (edgeList (square b) : Set Bond) = boxEdges b := by
  ext e
  simp only [Finset.mem_coe, mem_edgeList, mem_square, boxEdges, mem_ofPred_eq]
  aesop

theorem route_to_trip (h : Route (square b : Set Vertex) x y l) (w : Bond → ℝ≥0) :
    Trip b w x y (l.map w).sum := by
  induction h with
  | stay hx => exact Trip.stay (mem_square.mp hx)
  | snoc p hz hadj ih =>
    rw [List.map_cons, List.sum_cons, add_comm]
    exact ih.append (Trip.step ih.finish (mem_square.mp hz) hadj)

theorem append_routes {U : Set Vertex} {r : List Bond} (p : Route U x y l)
    (q : Route U y z r) : Route U x z (r ++ l) := by
  induction q with
  | stay => exact p
  | snoc q hz hadj ih => exact ih.snoc hz hadj

theorem trip_to_route {t : ℝ≥0} (h : Trip b w x y t) :
    ∃ r, Route (square b : Set Vertex) x y r ∧ (r.map w).sum = t := by
  induction h with
  | stay hx => exact ⟨[],Route.stay (mem_square.mpr hx),rfl⟩
  | step hx hy hadj => exact ⟨_,(Route.stay (mem_square.mpr hx)).snoc (mem_square.mpr hy) hadj,
      by simp⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨r, hr, hrc⟩ := ih₁
    obtain ⟨s, hs, hsc⟩ := ih₂
    exact ⟨_, append_routes hr hs, by simp [hrc,hsc,add_comm]⟩

theorem path_exists (hb : radius z + 2 ≤ b) : (paths (square b) 0 z).Nonempty := by
  obtain ⟨_,ht⟩ := trip_nonempty hb (fun _ ↦ 0)
  obtain ⟨l,hl,_⟩ := trip_to_route ht
  obtain ⟨r,hr,_⟩ := paths_dominates hl (fun _ ↦ 0)
  exact ⟨r,hr⟩

def pathMinimum (b : ℕ) (z : Vertex) (cost : Bond → ℚ) : ℚ :=
  let L := paths (square b) 0 z
  if h : L.Nonempty then L.inf' h (fun l ↦ (l.map cost).sum) else 0

theorem pathMinimum_eq (hb : radius z + 2 ≤ b) (S : Finset Bond) (s : S → Index n) :
    (pathMinimum b z (weigh S s) : ℝ) = boxTime b z (weighReal S s) := by
  have hp := path_exists hb
  simp only [pathMinimum, dite_eq_left hp]
  let cost := fun l : List Bond ↦ (l.map (weigh S s)).sum
  obtain ⟨l,hl,he⟩ := Finset.exists_mem_eq_inf' hp cost
  rw [he]
  change ((l.map (weigh S s)).sum : ℝ) = _
  rw [sum_weigh, NNReal.coe_inj]
  refine le_antisymm ?_ (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (route_to_trip (paths_route hl) _))
  apply le_csInf (trip_nonempty hb _)
  intro t ht
  obtain ⟨p,hp',hpt⟩ := trip_to_route ht
  obtain ⟨r,hr,hrc⟩ := paths_dominates hp' (weighReal S s)
  refine le_trans ?_ (hrc.trans_eq hpt)
  rw [← NNReal.coe_le_coe, ← sum_weigh, ← sum_weigh, Rat.cast_le]
  change cost l ≤ cost r
  rw [← he]
  exact Finset.inf'_le _ hr


def exactMean (c : Counts n) (b : ℕ) (z : Vertex) : ℚ :=
  localSum c (edgeList (square b)) fun s ↦
    pathMinimum b z (weigh (edgeList (square b)) s)

theorem exactMean_eq (hn : 0 < n) (c : {c // c ∈ enumerate n}) (hb : radius z + 2 ≤ b) :
    (exactMean c.val b z : ℝ) = finiteMean b z (decode hn c) := by
  rw [finiteMean_eq _ hb]
  apply localSum_eq hn c _ _ _ (boxTime_continuous hb).measurable
  · intro u v huv
    rw [square_edges] at huv
    exact boxTime_congr hb huv
  · exact pathMinimum_eq hb _

def graphList (n : ℕ) : Finset (Vertex × ℕ) :=
  (square n ×ˢ Finset.range (n+1)).filter fun p ↦ 0 < radius p.1 ∧ radius p.1 + 2 ≤ p.2

theorem mem_graphList {p : Vertex × ℕ} : p ∈ graphList n ↔ p ∈ graphs n := by
  simp only [graphList, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    mem_square, graphs, mem_ofPred_eq]
  omega

def exactCandidate (c : Counts n) (p : Grid n) (g : Vertex × ℕ) : ℚ :=
  let z := g.1
  let b := g.2
  let d (x y : ℤ) := |(x : ℚ)/n - (radius z : ℚ)⁻¹ * y|
  exactMean c b z / radius z + 1458 * max (d p.1.1.val z.1) (d p.1.2.val z.2) +
    (1 + 2*1458) * countFormula b / n

theorem exactCandidate_eq (hn : 0 < n) (c : {c // c ∈ enumerate n}) (p : Grid n)
    {g : Vertex × ℕ} (hg : g ∈ graphList n) :
    (exactCandidate c.val p g : ℝ) = candidate (decode hn c) (direction hn p).val n g := by
  have hb : radius g.1 + 2 ≤ g.2 := (mem_graphList.mp hg).2.1
  simp [exactCandidate, candidate, graphBound, penalty, direction, ray, point, dist_eq_norm,
    Prod.norm_def, Real.norm_eq_abs, exactMean_eq hn c hb]

def upperRat (c : Counts n) (p : Grid n) : ℚ :=
  (insert 1458 ((graphList n).image (exactCandidate c p))).min'
    (Finset.insert_nonempty _ _)

theorem upperRat_eq (hn : 0 < n) (c : {c // c ∈ enumerate n}) (p : Grid n) :
    (upperRat c.val p : ℝ) = upper (decode hn c) (direction hn p) n := by
  let S := insert 1458 ((graphList n).image (exactCandidate c.val p))
  have hmin (x : ℚ) (hx : x ∈ S) : upperRat c.val p ≤ x := Finset.min'_le S _ hx
  apply le_antisymm
  · rcases upper_attained (decode hn c) (direction hn p) n with h | ⟨g,hg,h⟩
    · rw [h]
      exact_mod_cast hmin 1458 (Finset.mem_insert_self _ _)
    · rw [← h, ← exactCandidate_eq hn c p (mem_graphList.mpr hg)]
      exact Rat.cast_le.mpr (hmin _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (mem_graphList.mpr hg))))
  · have hm : upperRat c.val p ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h, Rat.cast_ofNat]
      exact csInf_le (((graphs_finite n).image _).insert _).bddBelow (mem_insert _ _)
    · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
      rw [← he, exactCandidate_eq hn c p hg]
      exact upper_le_candidate (mem_graphList.mp hg)

theorem upperRat_row (hn : 0 < n) {π : normalizedLaws} (hπ : IsRow n π) (p : Grid n) :
    (upperRat (rowCounts π n) p : ℝ) = upper π (direction hn p) n := by
  let c := (rowEquiv hn).symm ⟨π,hπ⟩
  have he : decode hn c = π := congrArg Subtype.val ((rowEquiv hn).apply_symm_apply ⟨π,hπ⟩)
  exact (upperRat_eq hn c p).trans (congrArg (fun ν ↦ upper ν (direction hn p) n) he)

end Rounding

end ProofAtlas.FPP.Lattice

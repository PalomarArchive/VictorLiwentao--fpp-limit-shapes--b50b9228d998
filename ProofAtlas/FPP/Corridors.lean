module

public import ProofAtlas.FPP.CellIndependence
public import ProofAtlas.FPP.RayBlocks
public import ProofAtlas.FPP.Strip

/-!
# Parallel routes across a square

Each one-step trip stays in a box of radius three. Moving a horizontal
route up by eight units gives two independent costs. A vertical segment
at the left side of the square and a single connector at the endpoint
let us use either route to control the passage time from the origin.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

def up : Vertex := (0,1)
def offset : Vertex := 8 • up

def runCost (n : ℕ) (u d : Vertex) (w : Environment) : ℝ :=
  ∑ i ∈ Finset.range n, boxCost 3 d (u + i • d) w

def expensive (n : ℕ) (u d : Vertex) : Set Environment :=
  {w | 3000 * (n:ℝ) < runCost n u d w}

def corridor (u : Vertex) : Set Bond := ⋃ j : ℕ, shiftedEdges 3 (u + j • east)

theorem corridor_disjoint (u : Vertex) :
    Disjoint (corridor u) (corridor (u+offset)) := by
  simp only [corridor, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  intro i j
  apply shiftedEdges_disjoint
  simp [radius, offset, up, east]

theorem corridor_local (n : ℕ) (u : Vertex) :
    localEvent (corridor u) (expensive n u east) := by
  have hb : radius east + 2 ≤ 3 := by decide
  constructor
  · apply measurableSet_lt measurable_const
    exact Finset.measurable_sum _ fun i _ =>
      (boxTime_continuous hb).measurable.coe_nnreal_real.comp
        (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  intro w w' h he
  have eq : runCost n u east w = runCost n u east w' := by
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg NNReal.toReal
    apply boxTime_congr hb
    exact fun e he => h (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ he⟩)
  change _ < runCost n u east w'
  rw [← eq]
  exact he

theorem corridors_independent (ν : normalizedLaws) (n : ℕ) (u : Vertex) :
    field ν.val (expensive n u east ∩ expensive n (u+offset) east) =
      field ν.val (expensive n u east) * field ν.val (expensive n (u+offset) east) := by
  obtain ⟨A,hA,he⟩ := (corridor_local n u).factor
  obtain ⟨B,hB,hf⟩ := (corridor_local n (u+offset)).factor
  rw [he, hf]
  exact ((field_indep ν.val).indepFun_set _ _ (corridor_disjoint u)
    (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul A B hA hB

theorem run_bound {n j : ℕ} {u d : Vertex} {w : Environment} (hd : radius d = 1)
    (hj : j ≤ n) (h : w ∉ expensive n u d) :
    |travel (u+j • d) w - travel u w| ≤ 3000 * (n:ℝ) := by
  have hc : runCost n u d w ≤ 3000 * (n:ℝ) := le_of_not_gt h
  refine (stripCost_bounds hj u d w).trans (le_trans ?_ hc)
  unfold stripCost runCost
  rw [NNReal.coe_sum]
  exact Finset.sum_le_sum fun i _ => NNReal.coe_le_coe.mpr
    (passageTime_le_boxTime (by rw [hd]) _)

def site (u : Vertex) (i j : ℕ) : Vertex := u + j • up + i • east

theorem square_bound {n i j : ℕ} {u : Vertex} {w : Environment}
    (hn : 8 ≤ n) (hi : i < n) (hj : j < n)
    (left : w ∉ expensive (2*n) u up)
    (pair : w ∉ expensive n (u+j • up) east ∩ expensive n (u+j • up+offset) east)
    (conn : travel offset (shift (site u i j) w) ≤ n) :
    |travel (site u i j) w - travel u w| ≤ 10000 * (n:ℝ) := by
  have vert (k : ℕ) (hk : k ≤ 2*n) := run_bound (d := up) rfl hk left
  have base := vert j (by omega)
  by_cases h : w ∈ expensive n (u+j • up) east
  · have other : w ∉ expensive n (u+j • up+offset) east := fun hh => pair ⟨h,hh⟩
    have hor := run_bound (d := east) rfl hi.le other
    have hv := vert (j+8) (by omega)
    rw [add_smul, ← add_assoc, show (8:ℕ) • up = offset from rfl] at hv
    have hc := (passage_increment (site u i j) offset w).trans conn
    have eq : site u i j + offset = u+j • up+offset+i • east := by unfold site; abel
    rw [eq] at hc
    change |travel _ w - travel (site u i j) w| ≤ _ at hc
    apply (abs_sub_le _ (travel (u+j • up+offset+i • east) w) _).trans
    rw [abs_sub_comm (travel (site u i j) w)]
    refine (add_le_add hc ((abs_sub_le _ _ _).trans (add_le_add hor hv))).trans ?_
    push_cast
    linarith
  have hor := run_bound (d := east) rfl hi.le h
  refine ((abs_sub_le _ _ _).trans (add_le_add hor base)).trans ?_
  push_cast
  linarith

end ProofAtlas.FPP.Lattice

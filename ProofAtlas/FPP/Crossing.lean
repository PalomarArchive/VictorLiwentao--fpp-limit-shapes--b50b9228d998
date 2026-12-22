module

public import ProofAtlas.FPP.Cells
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.Minimal

/-!
# Finite crossing events

Dickson's lemma makes the finite dependence explicit even for zero weights.
At each pair of endpoints the edge multiplicities of all paths in the
enlarged window have finitely many minimal vectors. Their cost inequalities
suffice, and each is closed in the edge weights.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- A walk in a specified vertex set. Edges are recorded in reverse order. -/
inductive Route (U : Set Vertex) (x : Vertex) : Vertex → List Bond → Prop
  | stay (hx : x ∈ U) : Route U x x []
  | snoc {y z l} (p : Route U x y l) (hz : z ∈ U) (hadj : taxicab y z = 1) :
      Route U x z (s(y,z) :: l)

/-- Possible edge coordinates within a window. Only adjacent pairs are queried. -/
def bondsIn (U : Set Vertex) : Set Bond := Set.image2 (fun x y => s(x,y)) U U

theorem Route.finish {U : Set Vertex} {x y : Vertex} {l : List Bond} (h : Route U x y l) :
    y ∈ U := by
  cases h with
  | stay hx => exact hx
  | snoc _ hy _ => exact hy

theorem Route.edges {U : Set Vertex} {x y : Vertex} {l : List Bond} (h : Route U x y l) :
    ∀ e ∈ l, e ∈ bondsIn U := by
  induction h with
  | stay => simp
  | @snoc y z l p hz _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨y, p.finish, z, hz, rfl⟩
    exact ih e he

theorem enlarged_finite (H ℓ : ℕ) (i : Vertex) : (enlarged H ℓ i).Finite := by
  let W (j : ℤ) := Set.Ico (j * ℓ - (H : ℤ) * ℓ) ((j+1)*ℓ + (H : ℤ)*ℓ)
  have hW (j : ℤ) : (W j).Finite := Set.finite_Ico _ _
  exact (hW i.1).prod (hW i.2)

theorem bondsIn_finite {U : Set Vertex} (hU : U.Finite) : (bondsIn U).Finite :=
  hU.image2 _ hU

variable {U : Set Vertex} {x y : Vertex} {l : List Bond}

private theorem route_cost (h : Route U x y l) (hU : U.Finite) (w : Bond → ℝ≥0) :
    (l.map w).sum =
      ∑ e ∈ (bondsIn_finite hU).toFinset, l.count e • w e := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_subset
  · exact fun e he => (bondsIn_finite hU).mem_toFinset.mpr (h.edges e (List.mem_toFinset.mp he))
  · intro e _ he
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr he), zero_smul]

/-- A lower multiplicity vector cannot increase any nonnegative path cost. -/
private theorem cost_mono {r : List Bond} (hl : Route U x y l) (hr : Route U x y r)
    (hU : U.Finite) (h : ∀ e : bondsIn U, l.count e.val ≤ r.count e.val) (w : Bond → ℝ≥0) :
    (l.map w).sum ≤ (r.map w).sum := by
  rw [route_cost hl hU, route_cost hr hU]
  refine Finset.sum_le_sum fun e he => ?_
  rw [nsmul_eq_mul, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (h ⟨e, (bondsIn_finite hU).mem_toFinset.mp he⟩)) _

/-- Finitely many walks dominate all competitors at the same endpoints
simultaneously in every nonnegative environment. -/
theorem finite_routes (hU : U.Finite) (x y : Vertex) :
    ∃ S : Set (List Bond), S.Finite ∧ (∀ l ∈ S, Route U x y l) ∧
      ∀ r, Route U x y r → ∃ l ∈ S, ∀ w : Bond → ℝ≥0, (l.map w).sum ≤ (r.map w).sum := by
  let : Fintype (bondsIn U) := (bondsIn_finite hU).fintype
  let cnt (l : List Bond) (e : bondsIn U) := l.count e.val
  let P (f : bondsIn U → ℕ) := ∃ l, Route U x y l ∧ cnt l = f
  let M := {f | Minimal P f}
  have hfinite : M.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro f hf g hg hne hle
    exact hne (Minimal.eq_of_le hg (Minimal.prop hf) hle)
  have rep (f : M) : ∃ l, Route U x y l ∧ cnt l = f.val := (show Minimal P f.val from f.property).prop
  choose path hp using rep
  let : Fintype M := hfinite.fintype
  refine ⟨Set.range path, Set.finite_range _, ?_, fun r hr => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (hp f).1
  obtain ⟨m, hm, hm'⟩ := exists_minimal_le_of_wellFoundedLT P (cnt r) ⟨r, hr, rfl⟩
  let f : M := ⟨m, hm'⟩
  refine ⟨path f, ⟨f, rfl⟩, cost_mono (hp f).1 hr hU ?_⟩
  change cnt (path f) ≤ cnt r
  rw [(hp f).2]
  exact hm

def cheap (U : Set Vertex) (x y : Vertex) (B : ℝ) : Set (Bond → ℝ≥0) :=
  {w | ∃ l, Route U x y l ∧ ((l.map w).sum : ℝ) ≤ B}

theorem cheap_closed (hU : U.Finite) (x y : Vertex) (B : ℝ) :
    IsClosed (cheap U x y B) := by
  obtain ⟨S, hf, hr, hm⟩ := finite_routes hU x y
  have heq : cheap U x y B = ⋃ l ∈ S, {w : Bond → ℝ≥0 | ((l.map w).sum : ℝ) ≤ B} := by
    ext w
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨r, hp, hb⟩
      obtain ⟨l, hl, hle⟩ := hm r hp
      exact ⟨l, hl, (NNReal.coe_le_coe.mpr (hle w)).trans hb⟩
    · rintro ⟨l, hl, hb⟩
      exact ⟨l, hr l hl, hb⟩
  rw [heq]
  apply hf.isClosed_biUnion
  intro l _
  apply isClosed_le _ continuous_const
  have hcont (l : List Bond) : Continuous (fun w : Bond → ℝ≥0 => (l.map w).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons e l ih => exact (continuous_apply e).add ih
  exact NNReal.continuous_coe.comp (hcont _)

/-- Bottom left corner of a cell in lattice coordinates. -/
def base (ℓ : ℕ) (i : Vertex) : Vertex := (i.1 * ℓ, i.2 * ℓ)

/-- Event (3.2) in the origin cell, including equality at the threshold. -/
def crossing (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) : Set (Bond → ℝ≥0) :=
  ⋃ x ∈ enlarged 0 ℓ 0,
    ⋃ y ∈ {y ∈ enlarged H ℓ 0 | radius (y - x) = H*ℓ},
      cheap (enlarged H ℓ 0) x y (q (point (y-x)) + δ * (↑(H*ℓ : ℕ) : ℝ))

theorem crossing_closed (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) :
    IsClosed (crossing H ℓ q δ) :=
  (enlarged_finite _ _ _).isClosed_biUnion fun _ _ =>
    ((enlarged_finite _ _ _).subset (fun _ h => h.1)).isClosed_biUnion fun _ _ =>
      cheap_closed (enlarged_finite _ _ _) _ _ _

def badCell (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) (i : Vertex) : Set (Bond → ℝ≥0) :=
  shift (base ℓ i) ⁻¹' crossing H ℓ q δ

theorem badCell_measure (ν : ProbabilityMeasure ℝ≥0) (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ)
    (δ : ℝ) (i : Vertex) :
    field ν (badCell H ℓ q δ i) = field ν (crossing H ℓ q δ) := by
  exact (shift_measurePreserving ν (base ℓ i)).measure_preimage
    (crossing_closed _ _ _ _).measurableSet.nullMeasurableSet

end ProofAtlas.FPP.Lattice

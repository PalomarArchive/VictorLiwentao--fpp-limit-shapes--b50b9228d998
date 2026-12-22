module

public import ProofAtlas.FPP.PolarDistance
public import ProofAtlas.FPP.PolarVertices
public import ProofAtlas.FPP.PolygonMetric

/-! # Computing the rational polar distance of §4.3 -/

@[expose] public section

open scoped Pointwise NNReal
namespace ProofAtlas.FPP.Lattice.PolyEval

open Rounding Atoms Exclusion

/-- Every row includes the default origin, even when no certificate has passed. -/
def scaledRow {n : ℕ} (r : ℚ) (c : Counts n) : Finset (ℚ × ℚ) :=
  (insert 0 (LowerSearch.certified c)).image fun q => (r*q.1, r*q.2)

theorem scaledRow_nonempty {n : ℕ} (r : ℚ) (c : Counts n) : (scaledRow r c).Nonempty :=
  (Finset.insert_nonempty _ _).image _

theorem scaledRow_eq {n : ℕ} (hn : 0 < n) (r : ℚ) (c : {c // c ∈ enumerate n}) :
    rationalHull (scaledRow r c.val) = (r : ℝ) • polygon (decode hn c) n := by
  unfold rationalHull polygon
  rw [← convexHull_smul]
  congr 1
  have h : (↑(insert 0 (LowerSearch.certified c.val) : Finset (ℚ × ℚ)) : Set (ℚ × ℚ)) =
      insert 0 (kept (decode hn c) n) := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_insert, LowerSearch.certified_iff hn c, Set.mem_insert_iff]
    tauto
  rw [scaledRow, Finset.coe_image, h, Set.image_image, Set.image_insert_eq, Set.smul_set_insert]
  congr 1
  · simp [castPoint]
  · rw [← Set.image_smul, Set.image_image]
    simp [castPoint, Prod.smul_mk]

private theorem minimum_eq (K : Set Plane) (r : ℚ) (hr : 0 < r) (k : ℕ)
    (f : Counts (k+1) → ℚ)
    (hf : ∀ c ∈ enumerate (k+1), (f c : ℝ) = d₁ (polarBody K) (rationalHull (scaledRow r c))) :
    (((enumerate (k+1)).inf' (enumerate_nonempty k) f : ℚ) : ℝ) =
      polygonDistance K (r : ℝ).toNNReal k := by
  have eq (c : {c // c ∈ enumerate (k+1)}) :
      (f c.val : ℝ) = d₁ (polarBody K) ((r : ℝ) •
        polygon (rowEquiv (Nat.succ_pos k) c).val (k+1)) := by
    rw [hf _ c.property, scaledRow_eq (Nat.succ_pos k) r c]
    rfl
  unfold polygonDistance
  rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr.le)]
  apply le_antisymm
  · apply Finset.le_inf'
    intro π _
    obtain ⟨c,rfl⟩ := (rowEquiv (Nat.succ_pos k)).surjective π
    rw [← eq c]
    exact Rat.cast_le.mpr (Finset.inf'_le _ c.property)
  · obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' (enumerate_nonempty k) f
    rw [he, eq ⟨a,ha⟩]
    exact Finset.inf'_le _ (Finset.mem_univ (rowEquiv (Nat.succ_pos k) ⟨a,ha⟩))

/-- Exact finite minimum at manuscript level k+1. Its computation uses
only rational input data. The correctness theorem requires the origin
to lie in the interior of the input polygon. -/
def distanceRat (S : Finset (ℚ × ℚ)) (r : ℚ) (k : ℕ) : ℚ :=
  (enumerate (k+1)).inf' (enumerate_nonempty k) fun c =>
    metricRat (polarVertices S) (scaledRow r c) (Finset.insert_nonempty _ _)
      (scaledRow_nonempty r c)

theorem distanceRat_eq (S : Finset (ℚ × ℚ)) (h : (0 : Plane) ∈ interior (rationalHull S))
    (r : ℚ) (hr : 0 < r) (k : ℕ) :
    (distanceRat S r k : ℝ) = polygonDistance (rationalHull S) (r : ℝ).toNNReal k := by
  unfold distanceRat
  apply minimum_eq _ _ hr
  intro c _
  rw [polarVertices_eq S h]
  exact metricRat_eq _ _ _ _

/-- Effective enclosure of the distance to the entire budget class. -/
theorem distanceRat_error (S : Finset (ℚ × ℚ)) (h : (0 : Plane) ∈ interior (rationalHull S))
    (r : ℚ) (hr : 0 < r) (k : ℕ) :
    |budgetDistance (rationalHull S) (r : ℝ).toNNReal - distanceRat S r k| ≤
      (r : ℝ) * errorRat k := by
  have hpos := Rat.cast_pos (K := ℝ) |>.mpr hr
  rw [distanceRat_eq S h r hr]
  simpa only [Real.coe_toNNReal _ hpos.le] using
    polar_distance_bound (rationalHull S) (Real.toNNReal_pos.mpr hpos) k

/-- Search for a level meeting an absolute error target and evaluate it. -/
def estimate (S : Finset (ℚ × ℚ)) (r ε : ℚ) (hr : 0 < r) (hε : 0 < ε) : ℚ :=
  distanceRat S r (firstLevel (ε/r) (div_pos hε hr))

theorem estimate_spec (S : Finset (ℚ × ℚ)) (h : (0 : Plane) ∈ interior (rationalHull S))
    (r ε : ℚ) (hr : 0 < r) (hε : 0 < ε) :
    |budgetDistance (rationalHull S) (r : ℝ).toNNReal - estimate S r ε hr hε| < ε := by
  refine (distanceRat_error S h r hr _).trans_lt ?_
  rw [← Rat.cast_mul, Rat.cast_lt,mul_comm]
  exact (lt_div_iff₀ hr).mp (firstLevel_spec (ε/r) (div_pos hε hr))

end ProofAtlas.FPP.Lattice.PolyEval

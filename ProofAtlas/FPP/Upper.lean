module

public import ProofAtlas.FPP.TimeConstant
public import ProofAtlas.FPP.Directions

/-! # Finite upper entries in the radial test

At every level the upper table is a finite minimum of continuous
finite-graph expectations with the prescribed error and mesh terms.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ProofAtlas.FPP.Lattice

/-- A point of the signed grid, as an integer vector. -/
def numerator {n : ℕ} (p : Grid n) : Vertex := (p.1.1.val, p.1.2.val)

theorem numerator_radius {n : ℕ} (p : Grid n) : radius (numerator p) = n := by
  have h := p.property
  unfold radius numerator
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_max, Int.natCast_natAbs]
  exact h

theorem approximation_radius (x : Direction) (n : ℕ) :
    radius (approximation x.val n).1 = n + 1 := by
  have h : (approximation x.val n).1 = numerator (snap (n+1) x) := by
    simp [approximation, numerator, snap]
  rw [h, numerator_radius]

theorem radius_nsmul (x : Vertex) (n : ℕ) :
    radius (n • x) = n * radius x := by
  have h : ((radius (n • x) : ℕ) : ℝ) = (n : ℝ) * radius x := by
    rw [← point_norm, point_nsmul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), point_norm]
  exact_mod_cast h

def ray (z : Vertex) : Plane :=
  (radius z : ℝ)⁻¹ • point z

theorem ray_nsmul (x : Vertex) {n : ℕ} (hn : 0 < n) : ray (n • x) = ray x := by
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ray, radius_nsmul, point_nsmul, Nat.cast_mul, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hp, mul_one]
  rfl

def graphBound (ν : normalizedLaws) (x : Plane) (z : Vertex) (b : ℕ) : ℝ :=
  finiteMean b z ν / radius z + 1458 * dist x (ray z)

theorem graphBound_continuous (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    Continuous (fun p : normalizedLaws × Plane ↦ graphBound p.1 p.2 z b) := by
  unfold graphBound
  exact (((finiteMean_continuous hb).comp continuous_fst).div_const _).add (by fun_prop)

theorem planeTime_le_graphBound (ν : normalizedLaws) (x : Plane) (z : Vertex)
    {b : ℕ} (hz : 0 < radius z) (hb : radius z + 2 ≤ b) :
    planeTime ν x ≤ graphBound ν x z b :=
  planeTime_le_rawUpper ν x (z, ⟨_, hz⟩) hb

theorem tendsto_envelope_approximation (ν : normalizedLaws) (x : Plane) :
    Tendsto (fun n ↦ envelope ν x (approximation x n)) atTop (𝓝 (planeTime ν x)) := by
  simp_rw [envelope, ← planeTime_location]
  have h₁ := (planeTime_continuous ν).continuousAt.tendsto.comp (tendsto_location x)
  have h₂ := (tendsto_const_nhds (x := x)).dist (tendsto_location x)
  simpa only [dist_self, mul_zero, add_zero, Function.comp_def] using h₁.add (h₂.const_mul 1458)

/-- First approximate the direction, then use a long multiple of the lattice
ray, then a large finite box. All three choices remain fixed as laws vary. -/
theorem exists_graphBound_lt (ν : normalizedLaws) (x : Direction) {a : ℝ}
    (ha : planeTime ν x.val < a) :
    ∃ (z : Vertex) (b : ℕ), 0 < radius z ∧ radius z + 2 ≤ b ∧ graphBound ν x.val z b < a := by
  obtain ⟨n, hn⟩ := ((tendsto_envelope_approximation ν x.val).eventually (gt_mem_nhds ha)).exists
  let y := (approximation x.val n).1
  have hy : radius y = n + 1 := approximation_radius x n
  have hy' : 0 < radius y := by omega
  have hloc : ray y = location (approximation x.val n) := by
    unfold ray
    rw [hy]
    rfl
  have hval : timeConstant ν y / radius y + 1458 * dist x.val (ray y) < a := by
    rw [hy, hloc]
    exact hn
  have hlim := ((tendsto_meanTime_div ν y).div_const (radius y : ℝ)).add_const
    (1458 * dist x.val (ray y))
  obtain ⟨m, hm, hpos⟩ := ((hlim.eventually (gt_mem_nhds hval)).and
    (eventually_gt_atTop 0)).exists
  let z := m • y
  have hz : 0 < radius z := by rw [show z = m • y from rfl, radius_nsmul]; exact Nat.mul_pos hpos hy'
  have hmid : meanTime ν z / radius z + 1458 * dist x.val (ray z) < a := by
    unfold z
    rw [radius_nsmul, ray_nsmul y hpos, Nat.cast_mul, ← div_div]
    exact hm
  have hl := ((tendsto_finiteMean ν z).div_const (radius z : ℝ)).add_const
    (1458 * dist x.val (ray z))
  obtain ⟨k, hk⟩ := (hl.eventually (gt_mem_nhds hmid)).exists
  exact ⟨z, radius z + 2 + k, hz, by omega, hk⟩

/-- Valid pairs (z,b) from (2.6) at level n. -/
def graphs (n : ℕ) : Set (Vertex × ℕ) :=
  {p | 0 < radius p.1 ∧ radius p.1 + 2 ≤ p.2 ∧ p.2 ≤ n}

theorem graphs_finite (n : ℕ) : (graphs n).Finite := by
  have hI := finite_Icc (-(n : ℤ)) (n : ℤ)
  apply ((hI.prod hI).prod (finite_Iic n)).subset
  rintro ⟨x, b⟩ ⟨_, hx, hb⟩
  change (((-(n : ℤ) ≤ x.1 ∧ x.1 ≤ n) ∧ (-(n : ℤ) ≤ x.2 ∧ x.2 ≤ n)) ∧ b ≤ n)
  simp only [radius] at hx hb
  omega

/-- The paper's edge count as used in the correction term. -/
def countFormula (b : ℕ) : ℕ := 4*b*(2*b+1)

def penalty (b n : ℕ) : ℝ :=
  (1 + 2 * 1458) * countFormula b / n

def candidate (ν : normalizedLaws) (x : Plane) (n : ℕ) (p : Vertex × ℕ) : ℝ :=
  graphBound ν x p.1 p.2 + penalty p.2 n

/-- The upper test, evaluated on any normalized law and unit direction. -/
def upper (ν : normalizedLaws) (x : Direction) (n : ℕ) : ℝ :=
  sInf (insert 1458 (candidate ν x.val n '' graphs n))

theorem upper_attained (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    upper ν x n ∈ insert 1458 (candidate ν x.val n '' graphs n) := by
  exact (((graphs_finite n).image _).insert _).isCompact.sInf_mem (insert_nonempty _ _)

theorem upper_le_candidate {ν : normalizedLaws} {x : Direction} {n : ℕ} {p : Vertex × ℕ}
    (hp : p ∈ graphs n) : upper ν x n ≤ candidate ν x.val n p :=
  csInf_le (((graphs_finite n).image _).insert _).bddBelow (mem_insert_of_mem _ (mem_image_of_mem _ hp))

theorem planeTime_le_upper (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    planeTime ν x.val ≤ upper ν x n := by
  rcases upper_attained ν x n with h | ⟨p, hp, h⟩
  · rw [h]
    simpa [x.property] using planeTime_le_norm ν x.val
  · rw [← h]
    exact (planeTime_le_graphBound ν x.val _ hp.1 hp.2.1).trans
      (le_add_of_nonneg_right (by unfold penalty; positivity))

theorem upper_le_default (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    upper ν x n ≤ 1458 :=
  csInf_le (((graphs_finite n).image _).insert _).bddBelow (mem_insert _ _)


/-- Theorem 4.1, upper half of (4.2), in eventual-bound form. Both the
law and the observation point may vary along any sequence of levels. -/
theorem upper_eventually_lt {α : Type*} {l : Filter α}
    {ν : normalizedLaws} {x : Direction} {laws : α → normalizedLaws}
    {dirs : α → Direction} {levels : α → ℕ}
    (hν : Tendsto laws l (𝓝 ν)) (hx : Tendsto dirs l (𝓝 x)) (hn : Tendsto levels l atTop)
    {a : ℝ} (ha : planeTime ν x.val < a) :
    ∀ᶠ i in l, upper (laws i) (dirs i) (levels i) < a := by
  obtain ⟨z, b, hz, hb, hba⟩ := exists_graphBound_lt ν x ha
  have hu : Tendsto (fun i ↦ graphBound (laws i) (dirs i).val z b)
      l (𝓝 (graphBound ν x.val z b)) :=
    by
      unfold graphBound
      have hmean := (finiteMean_continuous hb).continuousAt.tendsto.comp hν
      have hloc : Tendsto (fun i ↦ (dirs i).val) l (𝓝 x.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp hx
      exact (hmean.div_const (radius z : ℝ)).add ((hloc.dist tendsto_const_nhds).const_mul _)
  have hp : Tendsto (fun i ↦ penalty b (levels i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hs := hu.add hp
  rw [add_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hba), hn.eventually (eventually_ge_atTop b)]
    with i hi hbi
  apply lt_of_le_of_lt (upper_le_candidate (p := (z, b)) ⟨hz, hb, hbi⟩)
  exact hi

/-- At a fixed law the finite upper entries converge to its time constant. -/
theorem upper_tendsto (ν : normalizedLaws) (x : Direction) :
    Tendsto (upper ν x) atTop (𝓝 (planeTime ν x.val)) := by
  refine tendsto_order.mpr ⟨fun _ h ↦ Eventually.of_forall fun n ↦
    h.trans_le (planeTime_le_upper ν x n), fun a ha ↦ ?_⟩
  exact upper_eventually_lt tendsto_const_nhds tendsto_const_nhds tendsto_id ha

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.CompactTests
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Data.Int.Interval

/-!
# Square directions and radial samples in the original planar domain
-/

@[expose] public section

namespace ProofAtlas.FPP

open Filter Topology

/-- The direction set in (1.1), with the product sup norm. -/
abbrev Direction := {x : ℝ × ℝ // ‖x‖ = 1}

/-- Possible integer numerators in one coordinate of `V_n`. -/
abbrev Numerator (n : ℕ) := Set.Icc (-(n : ℤ)) (n : ℤ)

/-- All grid points on the square boundary as numerator pairs. -/
abbrev Grid (n : ℕ) :=
  {p : Numerator n × Numerator n // max |p.1.val| |p.2.val| = (n : ℤ)}

variable {n : ℕ}

/-- The direction represented by an integer pair at positive level `n`. -/
noncomputable def direction (hn : 0 < n) (p : Grid n) : Direction := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨((p.1.1.val : ℝ) / n, (p.1.2.val : ℝ) / n), ?_⟩
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hn', max_div_div_right hn'.le]
  rw [div_eq_one_iff_eq hn'.ne']
  exact_mod_cast p.property

theorem floor_bounds (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |⌊(n : ℝ) * x⌋| ≤ (n : ℤ) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  obtain ⟨ha, hb⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
    simpa using mul_le_mul_of_nonneg_left ha hn
  · simpa using Int.floor_mono (mul_le_mul_of_nonneg_left hb hn)

theorem floor_boundary (n : ℕ) (x : ℝ) (hx : |x| = 1) :
    |⌊(n : ℝ) * x⌋| = (n : ℤ) := by
  rcases (abs_eq zero_le_one).mp hx with rfl | rfl
  · simp
  · have h : (n : ℝ) * (-1) = ((-(n : ℤ) : ℤ) : ℝ) := by simp
    rw [h, Int.floor_intCast]
    simp

/-- A pointwise choice in `V_n` by rounding both coordinates down.
The endpoint coordinate is preserved, also on the two negative sides. -/
noncomputable def snap (n : ℕ) (v : Direction) : Grid n := by
  have hv : max |v.val.1| |v.val.2| = 1 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using v.property
  have h1 := floor_bounds n v.val.1 ((le_max_left _ _).trans_eq hv)
  have h2 := floor_bounds n v.val.2 ((le_max_right _ _).trans_eq hv)
  refine ⟨(⟨_, abs_le.mp h1⟩, ⟨_, abs_le.mp h2⟩), le_antisymm (max_le h1 h2) ?_⟩
  rcases max_eq_iff.mp hv with ⟨ha, _⟩ | ⟨hb, _⟩
  · exact le_max_of_le_left (floor_boundary n _ ha).ge
  · exact le_max_of_le_right (floor_boundary n _ hb).ge

private theorem floor_error (hn : 0 < n) (x : ℝ) :
    |(⌊(n : ℝ) * x⌋ : ℝ) / n - x| ≤ 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', abs_of_nonpos
    (by linarith only [Int.floor_le ((n : ℝ) * x)])]
  apply div_le_div_of_nonneg_right _ hn'.le
  linarith only [Int.lt_floor_add_one ((n : ℝ) * x)]

/-- The mesh bound used in (4.1). -/
theorem snap_error (hn : 0 < n) (v : Direction) :
    dist (direction hn (snap n v)) v ≤ 1 / (n : ℝ) := by
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (floor_error hn v.val.1) (floor_error hn v.val.2)

/-- The directions converge along all levels, even though the grids need not be nested. -/
theorem tendsto_snap (v : Direction) :
    Tendsto (fun k => direction (Nat.succ_pos k) (snap (k+1) v)) atTop (𝓝 v) := by
  have hn : Tendsto (fun k => (↑(k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hn) (fun _ => dist_nonneg) (fun k => snap_error (Nat.succ_pos k) v)

variable {K : Set (ℝ × ℝ)}

/-- Radial length as the supremum of feasible nonnegative multipliers. -/
noncomputable def radius (K : Set (ℝ × ℝ)) (v : Direction) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ a • v.val ∈ K}

/-- The maximum in the paper exists and equals the reciprocal of the convex gauge. -/
theorem radius_isGreatest (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (v : Direction) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ a • v.val ∈ K} (gauge K v.val)⁻¹ := by
  have ho' := mem_interior_iff_mem_nhds.mp ho
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [v.property]; exact one_ne_zero)
  have hp := (gauge_pos (absorbent_nhds_zero ho') (hk.isVonNBounded ℝ)).mpr hv
  have hcrit (a : ℝ) (ha : 0 ≤ a) : a • v.val ∈ K ↔ a ≤ (gauge K v.val)⁻¹ := by
    have hm := gauge_le_one_iff_mem_closure (x := a • v.val) hc ho'
    rw [hk.isClosed.closure_eq, gauge_smul_of_nonneg ha, smul_eq_mul] at hm
    rw [← hm, ← one_div, le_div_iff₀ hp]
  exact ⟨⟨(inv_pos.mpr hp).le, (hcrit _ (inv_pos.mpr hp).le).mpr le_rfl⟩,
    fun a ha => (hcrit a ha.1).mp ha.2⟩

theorem reciprocal_radius (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (v : Direction) : 1 / radius K v = gauge K v.val := by
  rw [radius, (radius_isGreatest hk hc ho v).csSup_eq, one_div, inv_inv]

theorem continuous_reciprocal_radius (hk : IsCompact K) (hc : Convex ℝ K)
    (ho : 0 ∈ interior K) : Continuous (fun v => 1 / radius K v) := by
  simp_rw [reciprocal_radius hk hc ho]
  exact (continuous_gauge hc (mem_interior_iff_mem_nhds.mp ho)).comp continuous_subtype_val

theorem reciprocal_radius_pos (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (v : Direction) : 0 < 1 / radius K v := by
  rw [reciprocal_radius hk hc ho]
  apply (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp ho))
    (hk.isVonNBounded ℝ)).mpr
  exact norm_ne_zero_iff.mp (by rw [v.property]; exact one_ne_zero)

end ProofAtlas.FPP

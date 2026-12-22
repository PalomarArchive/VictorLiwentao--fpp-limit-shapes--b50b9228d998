module

public import ProofAtlas.FPP.Occurrence

/-! # A rectangle failing the finite tests at a quantitative rate -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

def rectangle : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2

def northDirection : Direction := ⟨(0,1), by simp [Prod.norm_def]⟩

theorem rectangle_east : radial rectangle eastDirection = 1 := by
  have he : IsGreatest {a : ℝ | 0 ≤ a ∧ a • eastDirection.val ∈ rectangle} 1 := by
    constructor
    · norm_num [eastDirection, rectangle]
    · intro x hx
      simpa [eastDirection] using (show x * 1 ≤ 1 from hx.2.1.2)
  rw [radial,ProofAtlas.FPP.radius,he.csSup_eq,div_one]

theorem rectangle_north : radial rectangle northDirection = 1/2 := by
  have he : IsGreatest {a : ℝ | 0 ≤ a ∧ a • northDirection.val ∈ rectangle} 2 := by
    constructor
    · norm_num [northDirection, rectangle]
    · intro x hx
      simpa [northDirection] using (show x * 1 ≤ 2 from hx.2.2.2)
  rw [radial,ProofAtlas.FPP.radius,he.csSup_eq]

theorem eta_nonneg (k : ℕ) : 0 ≤ (eta k : ℝ) := by
  obtain ⟨π,p,h⟩ := width_attained k
  rw [eta,Rat.cast_add,h]
  exact add_nonneg (by positivity) (gap_nonneg _ _ _)

theorem rectangle_test (k : ℕ) :
    1 / (4 * (1 / (↑(k+1:ℕ) : ℝ) + (eta k : ℝ))) ≤ test rectangle k := by
  let B := test rectangle k
  obtain ⟨c,⟨hc,hB⟩,ν,hν⟩ := (table k).approximate k (radial rectangle) profile
    (table_covers.witness k) (table_covers.width k) (B := B) (test_eq_phi rectangle k).ge
  have he : (table k).point (snap (k+1) eastDirection) = eastDirection := by
    ext <;> simp [direction,snap,eastDirection]
    positivity
  have hn : (table k).point (snap (k+1) northDirection) = northDirection := by
    ext <;> simp [direction,snap,northDirection]
    positivity
  have hx := hν (snap (k+1) eastDirection)
  have hy := hν (snap (k+1) northDirection)
  have heq : profile ν northDirection = profile ν eastDirection :=
    planeTime_swap ν (1,0)
  rw [he,rectangle_east] at hx
  rw [hn,rectangle_north,heq] at hy
  have hη := eta_nonneg k
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ B * _
  rw [mul_left_comm B, mul_add B, ← mul_div_assoc, mul_one]
  rw [sub_div] at hx hy
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1,
    mul_le_mul_of_nonneg_right hB hη, div_nonneg hc (Nat.cast_nonneg (k+1) (α := ℝ))]

theorem rectangle_diverges : Tendsto (test rectangle) atTop atTop := by
  apply tendsto_atTop_mono rectangle_test
  simp_rw [one_div]
  apply tendsto_inv_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hn : Tendsto (fun k => (↑(k+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa using (hn.inv_tendsto_atTop.add eta_tendsto).const_mul (4:ℝ)
  · refine Eventually.of_forall fun k => ?_
    rw [mem_Ioi]
    have hη := eta_nonneg k
    positivity

theorem rectangle_excluded : ¬ Occurs rectangle := by
  have hk : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ rectangle := (convex_Icc ..).prod (convex_Icc ..)
  rw [occurs_iff hk, generated_criterion hk hc]
  rintro ⟨_,B,hB⟩
  obtain ⟨k,hk'⟩ := (rectangle_diverges.eventually (eventually_gt_atTop B)).exists
  exact hk'.not_ge (hB (mem_range_self k))

end Examples

end ProofAtlas.FPP.Lattice

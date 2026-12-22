module

public import ProofAtlas.FPP.Polar
public import ProofAtlas.FPP.LawNorm

/-!
# Error in the polar distance to the class of realizable shapes

The actual class consists of polar bodies of admissible laws with a
specified positive moment budget and the singleton origin. We identify
it with the scaled polars of all normalized laws, including degeneracies.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

/-- The family of polars at budget c, with the singleton origin adjoined. -/
def budgetPolars (c : ℝ≥0) : Set (Set Plane) :=
  insert {0} {P | ∃ ν : AdmissibleLaw, momentScale ν.val ≤ c ∧ polarBody (limitShape ν) = P}

variable {c : ℝ≥0}

theorem polar_of_scale (ν : AdmissibleLaw) (ρ : normalizedLaws) (hc : 0 < c)
    (he : ν.val = scale ρ.val c) :
    polarBody (limitShape ν) = (c : ℝ) • timePolar ρ := by
  have hc' : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hμ := lawTime_scaled ν ρ hc he
  ext p
  constructor
  · intro h
    refine mem_smul_set.mpr ⟨(c : ℝ)⁻¹ • p, ?_, smul_inv_smul₀ hc'.ne' _⟩
    intro u
    have hu : 0 < lawTime ν u.val := lawTime_pos ν
      (norm_ne_zero_iff.mp (by rw [u.property]; exact one_ne_zero))
    have ha : (lawTime ν u.val)⁻¹ • u.val ∈ limitShape ν := by
      change lawTime ν _ ≤ 1
      rw [lawTime_smul, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
    have hp := h _ ha
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hu, mul_one, hμ] at hp
    rw [coord_comm, map_smul, smul_eq_mul, inv_mul_le_iff₀ hc', coord_comm]
    exact hp
  · rintro ⟨q,hq,rfl⟩ u hu
    rw [coord_comm, map_smul, smul_eq_mul, coord_comm]
    exact (mul_le_mul_of_nonneg_left (mem_timePolar_iff.mp hq u) hc'.le).trans
      ((hμ u).ge.trans hu)

private theorem timePolar_zero (ρ : normalizedLaws) (h : bondThreshold ≤ ρ.val {0}) :
    timePolar ρ = {0} := by
  ext p
  rw [mem_timePolar_iff, mem_singleton_iff]
  constructor
  · intro hp
    have hx := hp p
    rw [planeTime_eq_zero_of_supercritical ρ h, coord_apply] at hx
    exact Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  · rintro rfl u
    simpa [coord_apply] using planeTime_nonneg ρ u

private theorem exists_zero_polar : ∃ ρ : normalizedLaws, timePolar ρ = {0} := by
  let ν : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 0, inferInstance⟩
  have hν : scale ν 0 ∈ normalizedLaws := by
    change momentSq (scale ν 0) ≤ 1
    simp [momentSq_scale]
  refine ⟨⟨_,hν⟩, timePolar_zero _ ?_⟩
  change bondThreshold ≤ scale ν 0 {0}
  have he : scale ν 0 {0} = 1 := by
    have hm : Measurable (fun x : ℝ≥0 => 0 * x) := by fun_prop
    rw [scale, ProbabilityMeasure.map_apply ν hm.aemeasurable
      (measurableSet_singleton _)]
    simp
  exact bondThreshold_le_one.trans_eq he.symm

theorem budgetPolars_eq (hc : 0 < c) :
    budgetPolars c = range (fun ρ : normalizedLaws => (c : ℝ) • timePolar ρ) := by
  ext P
  constructor
  · rintro (rfl | ⟨ν,hm,rfl⟩)
    · obtain ⟨ρ,hρ⟩ := exists_zero_polar
      exact ⟨ρ, by simp [hρ]⟩
    have h : scale ν.val c⁻¹ ∈ normalizedLaws := by
      change momentSq (scale ν.val c⁻¹) ≤ 1
      rw [momentSq_scale, ← momentScale_sq ν.property.1, ← ENNReal.coe_mul, ← mul_pow]
      exact ENNReal.coe_le_one_iff.mpr
        (pow_le_one₀ zero_le (by rw [inv_mul_le_iff₀ hc, mul_one]; exact hm))
    let ρ : normalizedLaws := ⟨_,h⟩
    have he : ν.val = scale ρ.val c := by
      change ν.val = scale (scale ν.val c⁻¹) c
      rw [scale_scale, mul_inv_cancel₀ hc.ne', scale_one]
    exact ⟨ρ,(polar_of_scale ν ρ hc he).symm⟩
  · rintro ⟨ρ,rfl⟩
    rcases lt_or_ge (ρ.val {0}) bondThreshold with hρ | hρ
    · let ν : AdmissibleLaw := ⟨scale ρ.val c, scale_momentSq_finite ρ c, by
        rw [scale_zero_mass _ hc]
        exact hρ⟩
      exact Or.inr ⟨ν,scale_momentScale_le _ _,polar_of_scale ν ρ hc rfl⟩
    · exact Or.inl (by simp [timePolar_zero ρ hρ])

/-- Distance from the polar of the input body to the exact class. -/
def budgetDistance (K : Set Plane) (c : ℝ≥0) : ℝ :=
  sInf (d₁ (polarBody K) '' budgetPolars c)

/-- Minimum over the finitely many scaled polygons of level k+1. -/
def polygonDistance (K : Set Plane) (c : ℝ≥0) (k : ℕ) : ℝ :=
  Finset.univ.inf' (show (Finset.univ : Finset (TableRow k)).Nonempty from
    ⟨Classical.choice (rows_nonempty k), Finset.mem_univ _⟩)
    fun π => d₁ (polarBody K) ((c : ℝ) • polygon π.val (k+1))

/-- Equation (4.3), using the actual countable test error. -/
theorem polar_distance_bound (K : Set Plane) (hc : 0 < c) (k : ℕ) :
    |budgetDistance K c - polygonDistance K c k| ≤ (c : ℝ) * errorRat k := by
  unfold budgetDistance polygonDistance
  rw [budgetPolars_eq hc, abs_sub_le_iff]
  constructor
  · obtain ⟨π⟩ := rows_nonempty k
    obtain ⟨ρ, _, hρ⟩ := Finset.exists_mem_eq_inf'
      (show (Finset.univ : Finset (TableRow k)).Nonempty from ⟨π,Finset.mem_univ _⟩)
      (fun ρ => d₁ (polarBody K) ((c : ℝ) • polygon ρ.val (k+1)))
    rw [hρ]
    have h := polygon_error (polarBody K) (NNReal.coe_nonneg c) k ρ ρ.val
      (fun _ => ⟨le_rfl,planeTime_le_upper _ _ _⟩)
    have hb : BddBelow (d₁ (polarBody K) '' range (fun ν : normalizedLaws =>
        (c : ℝ) • timePolar ν)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨P,_,rfl⟩
      exact hausdorffDist_nonneg
    apply le_trans (sub_le_sub_right
      (csInf_le hb (mem_image_of_mem _ (mem_range_self ρ.val))) _)
    exact (abs_sub_le_iff.mp h).2
  · rw [sub_le_comm]
    obtain ⟨π⟩ := rows_nonempty k
    apply le_csInf ⟨_,mem_image_of_mem _ (mem_range_self π.val)⟩
    rintro _ ⟨P,⟨ρ,rfl⟩,rfl⟩
    obtain ⟨τ,hτ,h⟩ := Rounding.exists_covering_row ρ (Nat.succ_pos k)
    let r : TableRow k := ⟨τ,hτ⟩
    have he := polygon_error (polarBody K) (NNReal.coe_nonneg c) k r ρ h
    rw [sub_le_comm]
    exact (sub_le_sub_right (Finset.inf'_le _ (Finset.mem_univ r)) _).trans
      (abs_sub_le_iff.mp he).1

end ProofAtlas.FPP.Lattice

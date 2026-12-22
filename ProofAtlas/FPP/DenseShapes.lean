module

public import ProofAtlas.FPP.LayerMetric
public import ProofAtlas.FPP.Atoms
public import ProofAtlas.FPP.Tables

/-! # Density of finite-law shapes in the Hausdorff metric -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

/-- Scaling a mesh law preserves its finite support. -/
theorem fewAtoms_scale_row {π : normalizedLaws} {n : ℕ} (hπ : Rounding.IsRow n π)
    (c : ℝ≥0) : FewAtoms (scale π.val c) (n^5+1) := by
  let S := (Finset.Icc 0 (n^5)).image (fun i : ℕ ↦ c * ((i : ℝ≥0) / n))
  refine ⟨S, Finset.card_image_le.trans (by simp), ?_⟩
  rw [← (scale_law π.val c).measure_preimage S.measurableSet.compl.nullMeasurableSet,
    preimage_compl, ← mem_ae_iff]
  refine mem_of_superset ((mem_ae_iff_prob_eq_one (Rounding.mesh_measurable n)).mpr hπ.1) ?_
  intro t ht
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp ht
  exact Finset.mem_image.mpr ⟨i,hi,by rw [Set.mem_singleton_iff.mp he]⟩

/-- A row approximates the time constant uniformly on bounded sets,
with an explicit error factor given by its level. -/
theorem covering_row_times (ν : AdmissibleLaw) (k : ℕ) :
    ∃ π : TableRow k, ∀ v : Plane,
      (momentScale ν.val : ℝ) * planeTime π.val v ≤ lawTime ν v ∧
      lawTime ν v ≤ (momentScale ν.val : ℝ) * planeTime π.val v +
        (momentScale ν.val : ℝ) * (eta k : ℝ) * ‖v‖ := by
  obtain ⟨π,hπ,hbr⟩ := Rounding.exists_covering_row (unitLaw ν) (Nat.succ_pos k)
  refine ⟨⟨π,hπ⟩,fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv,lawTime_zero,planeTime_zero]
  have hp := norm_pos_iff.mpr hv
  let x : Direction := ⟨‖v‖⁻¹ • v,by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  have he : ‖v‖ • x.val = v := smul_inv_smul₀ hp.ne' _
  have hg : upper π x (k+1) - lower π x (k+1) ≤ (eta k : ℝ) :=
    gap_le_eta k ⟨π,hπ⟩ x
  have hi : planeTime (unitLaw ν) x.val ≤ planeTime π x.val + (eta k : ℝ) := by
    linarith only [hg,(hbr x).2,lower_le_planeTime π x (k+1)]
  have h1 := mul_le_mul_of_nonneg_left (hbr x).1 hp.le
  have h2 := mul_le_mul_of_nonneg_left hi hp.le
  rw [← abs_of_pos hp,← planeTime_smul,← planeTime_smul,he] at h1
  rw [mul_add,← abs_of_pos hp,← planeTime_smul,← planeTime_smul,he,
    abs_of_pos hp] at h2
  refine ⟨mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _), ?_⟩
  exact (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg (momentScale ν.val))).trans
    (by dsimp; exact le_of_eq (by ring))

private theorem hausdorff_upper {ν ρ : AdmissibleLaw} {b δ : ℝ} (hb : 0 < b)
    (hd : 0 < δ) (hδ : δ < b/2) (hν : ∀ y, b * ‖y‖ ≤ lawTime ν y)
    (h : ∀ y, lawTime ν y ≤ lawTime ρ y + δ * ‖y‖)
    (hi : limitShape ν ⊆ limitShape ρ) :
    dist (compactShape ν) (compactShape ρ) ≤ 2 * δ / b^2 := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist (by positivity)
    (fun x hx ↦ ⟨x,hi hx,by rw [dist_self]; positivity⟩) (fun y hy ↦ ?_)
  change lawTime ρ y ≤ 1 at hy
  have hyn : ‖y‖ ≤ 2 / b := by
    rw [le_div_iff₀ hb]
    linarith only [hy,hν y,h y,mul_le_mul_of_nonneg_right hδ.le (norm_nonneg y)]
  have hs : 0 ≤ 1 - δ / b := sub_nonneg.mpr ((div_le_one hb).mpr (by linarith))
  refine ⟨(1-δ/b) • y, ?_, ?_⟩
  · change lawTime ν _ ≤ 1
    rw [lawTime_smul,abs_of_nonneg hs]
    have hny := mul_le_mul_of_nonneg_left (hν y) (show 0 ≤ δ / b by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne'] at hny
    linarith only [hny,h y,hy]
  · rw [dist_eq_norm,show y - (1-δ/b) • y = (δ/b) • y by
        rw [sub_smul,one_smul,sub_sub_cancel],norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ δ / b)]
    exact (mul_le_mul_of_nonneg_left hyn (by positivity : 0 ≤ δ / b)).trans
      (le_of_eq (by ring))

/-- Every admissible law admits finite approximations from outside with
no increase in the four-sample moment scale. -/
theorem finite_shape_approx (ν : AdmissibleLaw) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : AdmissibleLaw) (k : ℕ), FewAtoms ρ.val k ∧
      momentScale ρ.val ≤ momentScale ν.val ∧ limitShape ν ⊆ limitShape ρ ∧
      dist (compactShape ν) (compactShape ρ) < ε := by
  let c := momentScale ν.val
  have hc : 0 < c :=
    momentScale_pos ν.property.1 (ν.property.2.trans_le bondThreshold_le_one)
  obtain ⟨b,hb,hν⟩ := lawTime_coercive ν
  obtain ⟨δ,hd,hδ⟩ := exists_between (show 0 < min (b/2) (ε*b^2/2) by positivity)
  obtain ⟨hδb,hδε⟩ := lt_min_iff.mp hδ
  obtain ⟨k,hk⟩ :=
    ((eta_tendsto.const_mul (c:ℝ)).eventually_lt_const
      (show (c:ℝ)*0 < δ by simpa)).exists
  obtain ⟨π,h⟩ := covering_row_times ν k
  have hg (y : Plane) : lawTime ν y ≤ (c:ℝ) * planeTime π.val y + δ * ‖y‖ :=
    (h y).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk.le (norm_nonneg y)))
  have hp : 0 < timeConstant π.val east := by
    rw [← planeTime_point]
    have hx : ‖point east‖ = 1 := by simp [point,east,Prod.norm_def]
    have he := hν (point east)
    have he' := hg (point east)
    rw [hx] at he he'
    exact pos_of_mul_pos_right (show 0 < (c:ℝ) * planeTime π.val (point east) by
      linarith only [hb,hδb,he,he']) (NNReal.coe_nonneg c)
  let ρ : AdmissibleLaw := ⟨scale π.val.val c,scale_momentSq_finite π.val c,
    by rw [scale_zero_mass _ hc]; exact subcritical_of_positive _ hp⟩
  have he := lawTime_scaled ρ π.val hc rfl
  have hi : limitShape ν ⊆ limitShape ρ := fun y hy ↦
    (he y).le.trans ((h y).1.trans hy)
  refine ⟨ρ,_,fewAtoms_scale_row π.property c,scale_momentScale_le π.val c,hi,?_⟩
  have hdist := hausdorff_upper hb hd hδb hν
    (fun y ↦ (hg y).trans (by rw [he])) hi
  exact hdist.trans_lt ((div_lt_iff₀ (by positivity : 0 < b^2)).mpr (by linarith only [hδε]))

/-- Section 8. Finite-law shapes are dense among admissible shapes. -/
theorem finite_shapes_dense :
    range compactShape ⊆ closure (compactShape '' {ρ : AdmissibleLaw | ∃ k, FewAtoms ρ.val k}) := by
  rintro _ ⟨ν,rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨ρ,k,hρ,_,_,hd⟩ := finite_shape_approx ν hε
  exact ⟨compactShape ρ,⟨ρ,⟨k,hρ⟩,rfl⟩,hd⟩

end ProofAtlas.FPP.Lattice

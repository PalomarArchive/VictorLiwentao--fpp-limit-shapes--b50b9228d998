module

public import ProofAtlas.FPP.Shape

/-!
# Scaling almost sure convergence back to the original law

A single full-probability event works for every error tolerance, ray
and bounded family of scaled endpoints. No moment of one edge is used.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Uniform relative error outside a finite set of lattice points. -/
def UniformError (g : Plane → ℝ) (w : Environment) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ z : Vertex, R ≤ radius z →
    |travel z w - g (point z)| ≤ ε * (radius z : ℝ)

/-- Normalized uniform convergence, including the zero seminorm. -/
def NormalizedLimit : Prop :=
  ∀ (ν : normalizedLaws) (ε : ℝ), 0 < ε →
    ∀ᵐ w ∂field ν.val, ∀ᶠ R : ℕ in atTop, ∀ z : Vertex, R ≤ radius z →
      |travel z w - planeTime ν (point z)| ≤ ε * (radius z : ℝ)

theorem NormalizedLimit.ae_uniformError (h : NormalizedLimit) (ν : normalizedLaws) :
    ∀ᵐ w ∂field ν.val, UniformError (planeTime ν) w := by
  have hv (n : ℕ) := h ν (1 / (n + 1 : ℝ)) (by positivity)
  filter_upwards [ae_all_iff.mpr hv] with w hw
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw n] with R hR z hz
  exact (hR z hz).trans (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _))

theorem NormalizedLimit.ae_lawTime (h : NormalizedLimit) (ν : AdmissibleLaw) :
    ∀ᵐ w ∂field ν.val, UniformError (lawTime ν) w := by
  let c := momentScale ν.val
  have hp : 0 < c := momentScale_pos ν.property.1
    (ν.property.2.trans_le bondThreshold_le_one)
  have hc := NNReal.coe_pos.mpr hp
  have hm : Measurable (fun x : ℝ≥0 => c⁻¹ * x) := by fun_prop
  have hs : MeasurePreserving (fun w : Environment => fun i => c⁻¹ * w i)
      (field ν.val) (field (unitLaw ν).val) :=
    ⟨measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i),
      (field_law hm (scale_law ν.val c⁻¹).hasLaw).map_eq⟩
  filter_upwards [hs.quasiMeasurePreserving.ae (h.ae_uniformError (unitLaw ν))] with w hw
  intro ε hε
  filter_upwards [hw (ε/c) (by positivity)] with R hR z hz
  have hh := mul_le_mul_of_nonneg_left (hR z hz) hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← abs_of_pos hc, ← abs_mul, mul_sub]
  unfold travel lawTime
  rw [passageTime_scale (inv_pos.mpr hp), NNReal.coe_mul, NNReal.coe_inv,
    mul_inv_cancel_left₀ hc.ne']

variable {g : Plane → ℝ} {w : Environment}

theorem UniformError.affine (h : UniformError g w) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Vertex, |travel z w - g (point z)| ≤ ε * (radius z : ℝ) + B := by
  obtain ⟨R,hR⟩ := (h ε hε).exists
  let J := Icc (-(R:ℤ)) (R:ℤ)
  have hJ : J.Finite := finite_Icc _ _
  obtain ⟨B,hB⟩ := ((hJ.prod hJ).image (fun z : Vertex => |travel z w - g (point z)|)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : R ≤ radius z
  · exact (hR z hz).trans (le_add_of_nonneg_right (le_max_right _ _))
  have hj : z ∈ J ×ˢ J := by
    change (-(R:ℤ) ≤ z.1 ∧ z.1 ≤ (R:ℤ)) ∧ (-(R:ℤ) ≤ z.2 ∧ z.2 ≤ (R:ℤ))
    unfold radius at hz
    omega
  exact (hB ⟨z,hj,rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_left (by positivity)))

/-- Equation (2.2) in epsilon form, with real scale parameter. -/
theorem UniformError.box (h : UniformError g w) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : Vertex, (radius z : ℝ) ≤ C * R →
      |travel z w - g (point z)| ≤ ε * R := by
  obtain ⟨B,_,hB⟩ := h.affine (show 0 < ε/2/C by positivity)
  filter_upwards [eventually_ge_atTop (B / (ε/2))] with R hR z hz
  have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ ε/2/C by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hh
  refine (hB z).trans ?_
  linarith [(div_le_iff₀ (by positivity)).mp hR]

theorem UniformError.ray (h : UniformError g w)
    (hg : ∀ (x : Plane) (t : ℝ), g (t • x) = |t| * g x) (z : Vertex) :
    Tendsto (fun n : ℕ => travel (n • z) w / n) atTop (𝓝 (g (point z))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb := h.box (C := radius z + 1) (by positivity) (show 0 < ε/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb, eventually_gt_atTop 0] with n hn hp
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr hp
  have he := hn (n • z) (by
    rw [radius_nsmul, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp'.le)
  rw [point_nsmul, hg, abs_of_pos hp'] at he
  rw [Real.dist_eq, div_sub' hp'.ne', abs_div, abs_of_pos hp', div_lt_iff₀ hp']
  exact he.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp')

theorem NormalizedLimit.ae_normalized_ray (h : NormalizedLimit) (ν : normalizedLaws) :
    ∀ᵐ w ∂field ν.val, ∀ z : Vertex,
      Tendsto (fun n : ℕ => travel (n • z) w / n) atTop (𝓝 (timeConstant ν z)) := by
  filter_upwards [h.ae_uniformError ν] with w hw z
  rw [← planeTime_point]
  exact hw.ray (planeTime_smul ν) z

theorem NormalizedLimit.ae_lawTime_ray (h : NormalizedLimit) (ν : AdmissibleLaw) :
    ∀ᵐ w ∂field ν.val, ∀ z : Vertex,
      Tendsto (fun n : ℕ => travel (n • z) w / n) atTop (𝓝 (lawTime ν (point z))) := by
  filter_upwards [h.ae_lawTime ν] with w hw z
  exact hw.ray (lawTime_smul ν) z

end ProofAtlas.FPP.Lattice

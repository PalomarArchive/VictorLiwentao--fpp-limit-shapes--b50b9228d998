module

public import ProofAtlas.FPP.Comparison

/-!
# The unit edge law and its diamond

The cost of an arbitrary walk dominates the taxi distance. Equality of
the time constant on the axes gives the matching bound by subadditivity.
This also supplies a direct proof that the bond threshold is positive.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

theorem momentSq_bounded {ν : ProbabilityMeasure ℝ≥0} {M : ℝ≥0}
    (h : ∀ᵐ x ∂ν.toMeasure, x ≤ M) : momentSq ν ≤ ↑(M^2) := by
  have h₀ : ∀ᵐ w ∂(fourSamples ν).toMeasure, w 0 ≤ M :=
    (measurePreserving_eval (fun _ : Fin 4 => ν.toMeasure) 0).quasiMeasurePreserving.ae h
  unfold momentSq
  calc
    _ ≤ ∫⁻ _ : Fin 4 → ℝ≥0, ↑(M^2) ∂(fourSamples ν).toMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [h₀] with w hw
      exact ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ zero_le ((minFour_le w 0).trans hw) _)
    _ = ↑(M^2) := by simp

def unitEdges : normalizedLaws := by
  let ν : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 1, inferInstance⟩
  refine ⟨ν, ?_⟩
  have h : ∀ᵐ x ∂ν.toMeasure, x ≤ 1 := by
    change ∀ᵐ x ∂Measure.dirac (1 : ℝ≥0), x ≤ 1
    simp [ae_dirac_eq]
  exact (momentSq_bounded h).trans_eq (by simp)

theorem ae_unitEdges : ∀ᵐ w ∂field unitEdges.val, w = (fun _ => 1) := by
  have h : ∀ᵐ x ∂unitEdges.val.toMeasure, x = 1 := by
    change ∀ᵐ x ∂Measure.dirac (1 : ℝ≥0), x = 1
    simp [ae_dirac_eq]
  have h' : ∀ᵐ w ∂field unitEdges.val, ∀ e, w e = 1 :=
    ae_all_iff.mpr fun e =>
      (measurePreserving_eval_infinitePi (fun _ : Bond => unitEdges.val.toMeasure) e
        ).quasiMeasurePreserving.ae h
  exact h'.mono fun _ hw => funext hw

theorem Trip.taxi_le {B : ℕ} {x y : Vertex} {t : ℝ≥0}
    (h : Trip B (fun _ => 1) x y t) : (taxicab x y : ℝ≥0) ≤ t := by
  induction h with
  | stay => simp [taxicab]
  | step _ _ he => simp [he]
  | @append x u y c d _ _ hc hd =>
    have h : taxicab x y ≤ taxicab x u + taxicab u y := by unfold taxicab; omega
    exact (show (taxicab x y : ℝ≥0) ≤ taxicab x u + (taxicab u y : ℝ≥0)
      by exact_mod_cast h).trans (add_le_add hc hd)

def oneNorm (u : Plane) := |u.1| + |u.2|

theorem oneNorm_smul (u : Plane) (a : ℝ) : oneNorm (a • u) = |a| * oneNorm u := by
  simp [oneNorm,abs_mul,mul_add]

theorem unitEdges_lower (u : Plane) : oneNorm u ≤ planeTime unitEdges u := by
  have hint (z : Vertex) : oneNorm (point z) ≤ planeTime unitEdges (point z) := by
    rw [planeTime_point]
    obtain ⟨w,rfl,hw⟩ := (ae_unitEdges.and (normalized_limit.ae_normalized_ray unitEdges)).exists
    refine ge_of_tendsto (hw z) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hlow : (taxicab 0 (n • z) : ℝ≥0) ≤ passageTime (n • z) (fun _ => 1) := by
      refine le_csInf (costSet_nonempty _ _) ?_
      rintro t ⟨B,ht⟩
      exact Trip.taxi_le ht
    have he (x : Vertex) : (taxicab 0 x : ℝ) = oneNorm (point x) := by
      have ha (a : ℤ) : |(a : ℝ)| = a.natAbs := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      simp only [taxicab, oneNorm, point, ha, Prod.fst_zero, Prod.snd_zero, zero_sub,
        Int.natAbs_neg, Nat.cast_add]
    have h' : (taxicab 0 (n • z) : ℝ) ≤ travel (n • z) (fun _ => 1) := by
      simpa only [travel, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hlow
    rw [he, point_nsmul, oneNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)] at h'
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact h'
  have hcont : Continuous oneNorm := by unfold oneNorm; fun_prop
  refine le_of_tendsto_of_tendsto' ((hcont.tendsto u).comp (tendsto_location u))
    (((planeTime_continuous unitEdges).tendsto u).comp (tendsto_location u)) fun n => ?_
  simp only [Function.comp_apply, location, oneNorm_smul, planeTime_smul]
  exact mul_le_mul_of_nonneg_left (hint _) (abs_nonneg _)

theorem unitEdges_axis : timeConstant unitEdges east = 1 := by
  have hl : 1 ≤ timeConstant unitEdges east := by
    have h := unitEdges_lower (point east)
    rw [planeTime_point] at h
    simpa [oneNorm,point,east] using h
  refine le_antisymm ((timeConstant_le_meanTime _ _).trans ?_) hl
  rw [← travel_integral]
  have h : travel east (fun _ => 1) ≤ 1 :=
    NNReal.coe_le_coe.mpr (passageTime_le
      (Trip.step (b := 1) (by decide) (by decide) (by decide)))
  refine (integral_mono_ae (travel_integrable _ _) (integrable_const 1)
    (ae_unitEdges.mono (fun w hw => by rw [hw]; exact h))).trans ?_
  simp

theorem unitEdges_time (u : Plane) : planeTime unitEdges u = oneNorm u := by
  refine le_antisymm ?_ (unitEdges_lower u)
  have h := planeTime_add_le unitEdges (u.1,0) (0,u.2)
  rw [← planeTime_swap unitEdges (0,u.2)] at h
  simpa [planeTime_axis, unitEdges_axis, oneNorm] using h

theorem bondThreshold_pos : 0 < bondThreshold :=
  lt_of_le_of_lt zero_le (subcritical_of_positive unitEdges (by rw [unitEdges_axis]; exact one_pos))

def unitEdgeLaw : AdmissibleLaw :=
  ⟨unitEdges.val, ne_top_of_le_ne_top ENNReal.one_ne_top unitEdges.property,
    subcritical_of_positive unitEdges (by rw [unitEdges_axis]; exact one_pos)⟩

theorem lawTime_unit (u : Plane) : lawTime unitEdgeLaw u = oneNorm u := by
  simpa [unitEdges_time] using lawTime_scaled unitEdgeLaw unitEdges (c := 1) one_pos
    (scale_one unitEdges.val).symm u

theorem hasLaw_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω => (1 : ℝ≥0)) unitEdgeLaw.val P :=
  ⟨measurable_const.aemeasurable, by rw [Measure.map_const, measure_univ, one_smul]; rfl⟩

end ProofAtlas.FPP.Lattice

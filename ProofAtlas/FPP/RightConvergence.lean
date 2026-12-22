module

public import ProofAtlas.FPP.RightUpper
public import ProofAtlas.FPP.ContactLower

/-!
# The right edge converges in probability to the last contact

The mean lower bound at a contact and the shape theorem upper bound
above that contact imply convergence in L¹, hence in probability.
No continuity theorem for oriented percolation is needed here.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented

private theorem rightScore_L1_bound (ν : AdmissibleLaw) {b ε : ℝ} (hb : 0 ≤ b)
    (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hmean : b*n ≤ ∫ w, rightScore n 0 w ∂field ν.val) :
    (∫ w, |rightScore n 0 w / n - b| ∂field ν.val) ≤
      2*ε + (field ν.val).real {w | (b+ε)*n ≤ rightScore n 0 w}*2 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Set Environment := {w | (b+ε)*n ≤ rightScore n 0 w}
  have hA : MeasurableSet A := measurableSet_le measurable_const (rightScore_measurable n 0)
  let g := A.indicator (fun _ ↦ (2 : ℝ))
  have hg : Integrable g (field ν.val) := (integrable_const _).indicator hA
  have hu := (rightScore_integrable ν.val n 0).div_const (n : ℝ)
  have hv : Integrable (fun w ↦ rightScore n 0 w / n - b) (field ν.val) :=
    hu.sub (integrable_const b)
  have hl (w : Environment) :
      |rightScore n 0 w / n - b| ≤ (2*ε+b) + g w - rightScore n 0 w / n := by
    by_cases hw : w ∈ A
    · have hmax : rightScore n 0 w / n ≤ 1 :=
        (div_le_one hp).mpr (by simpa using (le_abs_self _).trans (rightScore_abs n 0 w))
      rw [show g w = 2 from indicator_of_mem hw _, abs_le]
      constructor <;> linarith
    · have hmax : rightScore n 0 w / n < b+ε :=
        (div_lt_iff₀ hp).mpr (lt_of_not_ge hw)
      rw [show g w = 0 from indicator_of_notMem hw _, abs_le]
      constructor <;> linarith
  refine le_trans (integral_mono hv.abs (((integrable_const (2*ε+b)).add hg).sub hu) hl) ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  have hc : Integrable (fun w ↦ (2*ε+b)+g w) (field ν.val) := (integrable_const _).add hg
  rw [integral_sub hc hu, integral_add (integrable_const _) hg,
    integral_const, probReal_univ, one_smul, show g = A.indicator (fun _ ↦ (2 : ℝ)) from rfl,
    integral_indicator_const _ hA, smul_eq_mul, integral_div]
  have h := (le_div_iff₀ hp).mpr hmean
  unfold A
  linarith

variable {p : ℝ≥0} {b : ℝ}

theorem rightScore_L1 (hb : b ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, b < s → 1 < lawTime (twoPoint p) (diamondPoint s))
    (hmean : ∀ n : ℕ, b*n ≤ ∫ w, rightScore n 0 w ∂field (twoPoint p).val) :
    Tendsto (fun n : ℕ ↦ ∫ w, |rightScore n 0 w / n - b| ∂field (twoPoint p).val)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha ↦ Eventually.of_forall fun _ ↦
      ha.trans_le (integral_nonneg fun _ ↦ abs_nonneg _)
  intro a ha
  let ε := a/5
  have hε : 0 < ε := by unfold ε; positivity
  have hs := add_nonneg hb.1 hε.le
  have ht : Tendsto (fun n : ℕ ↦
      (field (twoPoint p).val).real {w | (b+ε)*n ≤ rightScore n 0 w}) atTop (𝓝 0) := by
    by_cases h : b+ε ≤ 1
    · exact rightScore_upper _ hs (hmax _ ⟨hs,h⟩ (by linarith))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : {w | (b+ε)*n ≤ rightScore n 0 w} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have hu : rightScore n 0 w ≤ n := by
        simpa using (le_abs_self _).trans (rightScore_abs n 0 w)
      exact (lt_mul_of_one_lt_left (Nat.cast_pos.mpr hn)
        (lt_of_not_ge h)).not_ge (le_trans hw hu)
    rw [he, measureReal_empty]
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn hh
  apply lt_of_le_of_lt (rightScore_L1_bound _ hb.1 hε hn (hmean n))
  change (field (twoPoint p).val).real {w | (b+ε)*n ≤ rightScore n 0 w} < ε at hh
  linarith [show ε = a/5 from rfl]

theorem rightLimit_of_means (hb : b ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, b < s → 1 < lawTime (twoPoint p) (diamondPoint s))
    (hmean : ∀ n : ℕ, b*n ≤ ∫ w, rightScore n 0 w ∂field (twoPoint p).val) :
    RightLimit p b := by
  have h : TendstoInMeasure (field (twoPoint p).val)
      (fun (n : ℕ) w ↦ rightScore n 0 w / n) atTop (fun _ ↦ b) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (rightScore_L1 hb hmax hmean)
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun n ↦ ?_
    have hi := ((rightScore_integrable (twoPoint p).val n 0).div_const (n : ℝ)).sub
      (integrable_const b)
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    have he := integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable
    simp only [Pi.sub_apply, Real.norm_eq_abs] at he
    simp only [Function.comp_apply, he]
    exact ENNReal.ofReal_toReal hi.hasFiniteIntegral.ne
  intro ε hε δ hδ
  have ht := (tendstoInMeasure_iff_dist.mp h ε hε).eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_gt_atTop 0, ht] with n hn hh
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine lt_of_le_of_lt (measure_mono ?_) hh
  intro w hw
  rw [mem_ofPred_eq, Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp,
    le_div_iff₀ hp]
  simpa [mul_comm] using hw

theorem rightLimit_of_contact (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint b) = 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, b < s → 1 < lawTime (twoPoint p) (diamondPoint s)) :
    RightLimit p b :=
  rightLimit_of_means hb hmax fun n ↦ contact_right_lower p hb hc n 0

end ProofAtlas.FPP.Lattice.Oriented

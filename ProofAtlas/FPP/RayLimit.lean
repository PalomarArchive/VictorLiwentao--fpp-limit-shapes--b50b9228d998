module

public import ProofAtlas.FPP.RayBlocks

/-! # Directional L¹ convergence for planar passage times

For each direction z the mean positive deviation from the asymptotic
mean is subadditive in the number of steps. Its rate is bounded by the gap
between every fixed box mean and the time constant. Applying this bound on
longer multiples forces the rate to vanish.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {b : ℕ} {z : Vertex}

def excess (ν : normalizedLaws) (z : Vertex) (w : Environment) :=
  max (travel z w - timeConstant ν z) 0

theorem excess_integrable (ν : normalizedLaws) (z : Vertex) :
    Integrable (excess ν z) (field ν.val) :=
  ((travel_integrable ν z).sub (integrable_const _)).pos_part

def meanExcess (ν : normalizedLaws) (z : Vertex) :=
  ∫ w, excess ν z w ∂field ν.val

theorem meanExcess_nonneg (ν : normalizedLaws) (z : Vertex) : 0 ≤ meanExcess ν z :=
  integral_nonneg fun _ ↦ le_max_right _ _

theorem meanExcess_subadditive (ν : normalizedLaws) (z : Vertex) :
    Subadditive (fun n : ℕ ↦ meanExcess ν (n • z)) := by
  intro m n
  let x := m • z
  let y := n • z
  have h (w : Environment) : excess ν ((m+n) • z) w ≤
      excess ν x w + excess ν y (shift x w) := by
    have htime : timeConstant ν ((m+n) • z) = timeConstant ν x + timeConstant ν y := by
      unfold x y
      rw [timeConstant_nsmul, timeConstant_nsmul, timeConstant_nsmul, Nat.cast_add, add_mul]
    unfold excess
    rw [htime, add_smul]
    apply max_le
    · change travel (x+y) w - _ ≤ _
      linarith [travel_add x y w, le_max_left (travel x w - timeConstant ν x) (0 : ℝ),
        le_max_left (travel y (shift x w) - timeConstant ν y) (0 : ℝ)]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hs := (shift_measurePreserving ν.val x).hasLaw
  have hy := excess_integrable ν y
  have hsy := hs.integrable_comp hy
  have hi := integral_mono (excess_integrable ν ((m+n) • z)) ((excess_integrable ν x).add hsy) h
  simp only [Pi.add_apply] at hi
  rw [integral_add (excess_integrable ν x) hsy, hs.integral_comp hy.aestronglyMeasurable] at hi
  exact hi

theorem meanExcess_bddBelow (ν : normalizedLaws) (z : Vertex) :
    BddBelow (range fun n : ℕ ↦ meanExcess ν (n • z) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (meanExcess_nonneg ν _) (Nat.cast_nonneg _)

def rate (ν : normalizedLaws) (z : Vertex) : ℝ := (meanExcess_subadditive ν z).lim

theorem tendsto_rate (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ meanExcess ν (n • z) / n) atTop (𝓝 (rate ν z)) :=
  (meanExcess_subadditive ν z).tendsto_lim (meanExcess_bddBelow ν z)

theorem rate_nonneg (ν : normalizedLaws) (z : Vertex) : 0 ≤ rate ν z :=
  ge_of_tendsto' (tendsto_rate ν z) fun _ ↦
    div_nonneg (meanExcess_nonneg ν _) (Nat.cast_nonneg _)

theorem rate_nsmul (ν : normalizedLaws) (z : Vertex) {m : ℕ} (hm : 0 < m) :
    rate ν (m • z) = m * rate ν z := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have ht : Tendsto (fun n : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm) tendsto_id
  apply tendsto_nhds_unique (tendsto_rate ν (m • z))
  refine (((tendsto_rate ν z).comp ht).const_mul (m : ℝ)).congr fun n ↦ ?_
  simp only [Function.comp_apply, mul_smul, Nat.cast_mul]
  rw [← div_div, mul_div_cancel₀ _ hm']

def blockError (ν : normalizedLaws) (b : ℕ) (z : Vertex) (r n : ℕ) (w : Environment) : ℝ :=
  |(∑ i ∈ Finset.range n, block b z r i w) / (n : ℝ) - finiteMean b z ν|

theorem blockError_integrable (ν : normalizedLaws) (hb : radius z + 2 ≤ b) (r n : ℕ) :
    Integrable (blockError ν b z r n) (field ν.val) := by
  have hi (i : ℕ) : Integrable (block b z r i) (field ν.val) := boxCost_integrable ν _ hb
  exact (((integrable_finsetSum (Finset.range n) (fun i _ ↦ hi i)).div_const _).sub
    (integrable_const _)).abs

theorem excess_le_blocks (ν : normalizedLaws) (hb : radius z + 2 ≤ b)
    {n : ℕ} (hn : 0 < n) (w : Environment) :
    excess ν ((n*stride b) • z) w / n ≤
      (∑ r ∈ Finset.range (stride b), blockError ν b z r n w) +
      ↑(stride b) * (finiteMean b z ν - timeConstant ν z) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : timeConstant ν z ≤ finiteMean b z ν :=
    (timeConstant_le_meanTime _ _).trans (meanTime_le_finiteMean ν hb)
  have hu := div_le_div_of_nonneg_right (travel_le_blocks hb n w) hp.le
  rw [Finset.sum_div] at hu
  have he : (∑ r ∈ Finset.range (stride b),
      (∑ i ∈ Finset.range n, block b z r i w) / (n : ℝ)) ≤
      (∑ r ∈ Finset.range (stride b), blockError ν b z r n w) + ↑(stride b) * finiteMean b z ν := by
    have h (r : ℕ) := sub_le_iff_le_add.mp (le_abs_self
      ((∑ i ∈ Finset.range n, block b z r i w) / (n : ℝ) - finiteMean b z ν))
    simpa only [blockError, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range (stride b)) (fun r _ ↦ h r)
  unfold excess
  rw [timeConstant_nsmul, Nat.cast_mul, ← max_div_div_right hp.le, zero_div]
  apply max_le
  · rw [sub_div, mul_assoc, mul_div_cancel_left₀ _ hp.ne']
    linarith [hu.trans he]
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht))

theorem meanExcess_le_blocks (ν : normalizedLaws) (hb : radius z + 2 ≤ b)
    {n : ℕ} (hn : 0 < n) :
    meanExcess ν ((n*stride b) • z) / n ≤
      (∑ r ∈ Finset.range (stride b), ∫ w, blockError ν b z r n w ∂field ν.val) +
      ↑(stride b) * (finiteMean b z ν - timeConstant ν z) := by
  have h₁ := (excess_integrable ν ((n*stride b) • z)).div_const (n : ℝ)
  have h₂ := integrable_finsetSum (Finset.range (stride b)) (fun r _ ↦ blockError_integrable ν hb r n)
  have h₃ := integrable_const (μ := field ν.val)
    (↑(stride b) * (finiteMean b z ν - timeConstant ν z))
  have h := integral_mono h₁ (h₂.add h₃) (excess_le_blocks ν hb hn)
  simp only [Pi.add_apply] at h
  rw [integral_div, integral_add h₂ h₃,
    integral_finsetSum _ (fun r _ ↦ blockError_integrable ν hb r n), integral_const] at h
  simpa [meanExcess] using h

theorem rate_le_gap (ν : normalizedLaws) (hz : 0 < radius z) (hb : radius z + 2 ≤ b) :
    rate ν z ≤ finiteMean b z ν - timeConstant ν z := by
  have hpos : 0 < stride b := by simp [stride]
  have hr := tendsto_rate ν (stride b • z)
  simp only [← mul_smul, rate_nsmul ν z hpos] at hr
  have hs : Tendsto (fun n ↦ ∑ r ∈ Finset.range (stride b),
      ∫ w, blockError ν b z r n w ∂field ν.val) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, blockError] using
      tendsto_finsetSum (Finset.range (stride b)) (fun r _ ↦ block_lln ν hz hb r)
  have hsum := hs.add_const (↑(stride b) * (finiteMean b z ν - timeConstant ν z))
  rw [zero_add] at hsum
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hpos)
  exact le_of_tendsto_of_tendsto hr hsum
    ((eventually_gt_atTop 0).mono fun _ hn ↦ meanExcess_le_blocks ν hb hn)

theorem rate_le_mean_gap (ν : normalizedLaws) (hz : 0 < radius z) :
    rate ν z ≤ meanTime ν z - timeConstant ν z :=
  ge_of_tendsto' ((tendsto_finiteMean ν z).sub_const (timeConstant ν z)) fun _ ↦
    rate_le_gap ν hz (by omega)

theorem rate_eq_zero (ν : normalizedLaws) (z : Vertex) : rate ν z = 0 := by
  by_cases hz : 0 < radius z
  · have h := (tendsto_meanTime_div ν z).sub_const (timeConstant ν z)
    rw [sub_self] at h
    apply le_antisymm _ (rate_nonneg ν z)
    apply ge_of_tendsto h
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < radius (n • z) := by rw [radius_nsmul]; exact Nat.mul_pos hn hz
    have hh := rate_le_mean_gap ν hp
    rw [rate_nsmul ν z hn, timeConstant_nsmul] at hh
    rw [le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.mpr hn), add_mul]
    linarith
  · have h0 : z = 0 := by simp [radius, Prod.ext_iff] at hz ⊢; omega
    have ht := rate_nsmul ν z (m := 2) (by decide)
    simp [h0] at ht ⊢
    linarith

theorem tendsto_travel_L1 (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ ∫ w, |travel (n • z) w / (n : ℝ) - timeConstant ν z| ∂field ν.val)
      atTop (𝓝 0) := by
  have h := ((tendsto_rate ν z).const_mul 2).sub
    ((tendsto_meanTime_div ν z).sub_const (timeConstant ν z))
  rw [rate_eq_zero, mul_zero, sub_self, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi := (travel_integrable ν (n • z)).div_const (n : ℝ)
  have hj := integrable_const (μ := field ν.val) (timeConstant ν z)
  have he := (excess_integrable ν (n • z)).div_const (n : ℝ)
  have hid (w : Environment) : |travel (n • z) w / (n : ℝ) - timeConstant ν z| =
      2 * (excess ν (n • z) w / n) - (travel (n • z) w / n - timeConstant ν z) := by
    rw [excess, timeConstant_nsmul, ← max_div_div_right hp.le, sub_div, zero_div,
      mul_div_cancel_left₀ _ hp.ne']
    generalize travel (n • z) w / (n : ℝ) - timeConstant ν z = d
    rcases le_total d 0 with hd | hd
    · rw [abs_of_nonpos hd, max_eq_right hd]; ring
    · rw [abs_of_nonneg hd, max_eq_left hd]; ring
  simp_rw [hid]
  have hdiff : Integrable (fun w ↦ travel (n • z) w / (n : ℝ) - timeConstant ν z)
      (field ν.val) := hi.sub hj
  rw [integral_sub (he.const_mul _) hdiff, integral_const_mul, integral_div,
    integral_sub hi hj, integral_div, travel_integral, integral_const]
  simp [meanExcess]

theorem tendsto_travel_probability (ν : normalizedLaws) (z : Vertex) :
    TendstoInMeasure (field ν.val) (fun (n : ℕ) w ↦ travel (n • z) w / (n : ℝ))
      atTop (fun _ ↦ timeConstant ν z) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_travel_L1 ν z))
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun n ↦ ?_
  have hint := ((travel_integrable ν (n • z)).div_const (n : ℝ)).sub
    (integrable_const (timeConstant ν z))
  rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
  have he := integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable
  simp only [Pi.sub_apply, Real.norm_eq_abs] at he
  simp only [Function.comp_apply, he]
  exact ENNReal.ofReal_toReal hint.hasFiniteIntegral.ne

end ProofAtlas.FPP.Lattice

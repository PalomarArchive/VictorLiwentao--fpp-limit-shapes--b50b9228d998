module

public import ProofAtlas.FPP.Percolation

/-! # A positive time constant implies strict subcriticality
Interior certificates for the four signed coordinate directions forbid
unbounded zero-cost connections. They persist when one adds a small atom
at zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

theorem eventually_bounded_projection (ν : normalizedLaws) {c : ℝ} (hc : 0 < c)
    (hcν : 2*c ≤ timeConstant ν east) (q : Plane →ₗ[ℝ] ℝ) (hq : ∀ v, q v ≤ ‖v‖) :
    ∀ᶠ ρ in 𝓝 ν.val, ∀ᵐ w ∂field ρ, ∃ C : ℝ, ∀ z, Link univ w 0 z → q (point z) ≤ C := by
  let f := c • q
  have hf (v : Plane) : f v ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left (hq _) hc.le
  have slack (v : Plane) : f v + 4*(c/4)*‖v‖ ≤ planeTime ν v := by
    refine le_trans ?_ (planeTime_lower ν v)
    linarith [hf v, mul_le_mul_of_nonneg_right hcν (norm_nonneg v)]
  have hδ : 0 < c/4 := by positivity
  obtain ⟨H, ℓ, hH, hℓ, sep, rare⟩ := interior_certificate ν hc.le hf hδ slack
  filter_upwards [rare] with ρ hρ
  filter_upwards [ae_passage_lower ρ hH hℓ hc.le hf hδ sep hρ.le] with w hw
  obtain ⟨M, hM⟩ := hw
  refine ⟨max M ((ℓ:ℝ) + (↑(H*ℓ : ℕ) : ℝ)), fun z hz ↦ ?_⟩
  rcases le_or_gt ‖point z‖ M with h | h
  · exact (hq _).trans (le_max_of_le_left h)
  obtain ⟨_, ht⟩ := hz.trip
  have htime : passageTime z w = 0 := nonpos_iff_eq_zero.mp (passageTime_le ht)
  have hp := hM z h
  rw [htime, NNReal.coe_zero, sub_nonpos] at hp
  exact le_max_of_le_right ((mul_le_mul_iff_right₀ hc).mp hp)

theorem eventually_no_infiniteCluster (ν : normalizedLaws) (h : 0 < timeConstant ν east) :
    ∀ᶠ ρ in 𝓝 ν.val, field ρ infiniteCluster = 0 := by
  let c := timeConstant ν east / 2
  have hc := half_pos h
  have hb : 2*c ≤ timeConstant ν east := by unfold c; linarith
  have he := eventually_bounded_projection ν hc hb
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  have hf (v : Plane) : |f v| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le v)
  have hg (v : Plane) : |g v| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.le.trans (norm_snd_le v)
  filter_upwards [he f (fun v ↦ (le_abs_self _).trans (hf v)),
    he (-f) (fun v ↦ (neg_le_abs _).trans (hf v)),
    he g (fun v ↦ (le_abs_self _).trans (hg v)),
    he (-g) (fun v ↦ (neg_le_abs _).trans (hg v))] with ρ h₁ h₂ h₃ h₄
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h₁,h₂,h₃,h₄] with w h₁' h₂' h₃' h₄'
  obtain ⟨a, ha⟩ := h₁'
  obtain ⟨b, hb⟩ := h₂'
  obtain ⟨c, hc⟩ := h₃'
  obtain ⟨d, hd⟩ := h₄'
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max a b) (max c d))
  intro hw
  obtain ⟨z, hz, ho⟩ := hw n
  have hle : ‖point z‖ ≤ max (max a b) (max c d) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le_max ?_ ?_
    · rw [abs_eq_max_neg]
      exact max_le_max (ha _ ho) (hb _ ho)
    · rw [abs_eq_max_neg]
      exact max_le_max (hc _ ho) (hd _ ho)
  rw [point_norm] at hle
  exact hn.not_ge ((Nat.cast_le.mpr hz).trans hle)

def sprinkleRate (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℝ≥0)

theorem sprinkleRate_pos (n : ℕ) : 0 < sprinkleRate n := by unfold sprinkleRate; positivity

theorem sprinkleRate_le (n : ℕ) : sprinkleRate n ≤ 1 := by
  unfold sprinkleRate
  rw [div_le_iff₀ (by positivity), one_mul]
  exact le_add_self

/-- Independently replace an edge time by 0 with probability 1/(n+1). -/
def sprinkle (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  ⟨(sprinkleRate n : ℝ≥0∞) • Measure.dirac 0 +
    (↑(1 - sprinkleRate n) : ℝ≥0∞) • ν.toMeasure,
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le (sprinkleRate_le n), ENNReal.coe_one]⟩⟩

theorem sprinkle_measure (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) :
    (sprinkle ν n).toMeasure = (sprinkleRate n : ℝ≥0∞) • Measure.dirac 0 +
    (↑(1 - sprinkleRate n) : ℝ≥0∞) • ν.toMeasure := rfl

theorem sprinkle_tendsto (ν : ProbabilityMeasure ℝ≥0) : Tendsto (sprinkle ν) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hr : Tendsto (fun n ↦ (sprinkleRate n : ℝ)) atTop (𝓝 0) := by
    simp only [sprinkleRate, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hi := hr.smul (tendsto_const_nhds (x := f 0)) |>.add
    ((tendsto_const_nhds (x := (1:ℝ))).sub hr |>.smul
      (tendsto_const_nhds (x := ∫ x, f x ∂ν.toMeasure)))
  simp only [zero_smul, sub_zero, one_smul, zero_add] at hi
  refine hi.congr fun n ↦ ?_
  rw [sprinkle_measure, integral_add_measure ((f.integrable (Measure.dirac 0)).smul_measure
    (ENNReal.coe_ne_top (r := sprinkleRate n))) ((f.integrable ν.toMeasure).smul_measure
    (ENNReal.coe_ne_top (r := 1 - sprinkleRate n))), integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_sub (sprinkleRate_le _), NNReal.coe_one]

theorem sprinkle_increases {ν : ProbabilityMeasure ℝ≥0} (hν : ν {0} < 1) (n : ℕ) :
    ν {0} < sprinkle ν n {0} := by
  have hcoe : ν.toMeasure {0} = (ν {0} : ℝ≥0∞) := by
    rw [ProbabilityMeasure.coeFn_def]
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  have h : sprinkle ν n {0} = sprinkleRate n + (1-sprinkleRate n) * ν {0} := by
    change (((sprinkle ν n).toMeasure {0}).toNNReal) = _
    rw [sprinkle_measure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, smul_eq_mul, mul_one, hcoe,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.toNNReal_coe]
  rw [h]
  have hp : 0 < (sprinkleRate n : ℝ) := NNReal.coe_pos.mpr (sprinkleRate_pos _)
  have hx : (ν {0} : ℝ) < 1 := by exact_mod_cast hν
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub (sprinkleRate_le _),
    NNReal.coe_one]
  nlinarith

/-- Strictness holds even if the behavior exactly at criticality is unknown. -/
theorem subcritical_of_positive (ν : normalizedLaws) (h : 0 < timeConstant ν east) :
    ν.val {0} < bondThreshold := by
  have he := eventually_no_infiniteCluster ν h
  have hν : ν.val {0} < 1 := by
    refine lt_of_le_of_ne (ProbabilityMeasure.apply_le_one _ _) fun h₀ ↦ ?_
    have hm := he.self_of_nhds
    rw [percolation_probability, h₀, theta_one] at hm
    exact one_ne_zero hm
  obtain ⟨n, hn⟩ := ((sprinkle_tendsto ν.val).eventually he).exists
  rw [percolation_probability] at hn
  exact (sprinkle_increases hν n).trans_le (le_bondThreshold hn)

theorem planeTime_eq_zero_of_supercritical (ν : normalizedLaws)
    (h : bondThreshold ≤ ν.val {0}) (v : Plane) : planeTime ν v = 0 :=
  planeTime_vanish ν (le_antisymm
    (le_of_not_gt fun hp ↦ h.not_gt (subcritical_of_positive ν hp)) (timeConstant_nonneg _ _)) v

end ProofAtlas.FPP.Lattice

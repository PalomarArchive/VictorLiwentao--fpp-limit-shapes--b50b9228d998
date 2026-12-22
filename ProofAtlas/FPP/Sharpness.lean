module

public import ProofAtlas.FPP.Gain
public import ProofAtlas.FPP.PositiveFlux
public import ProofAtlas.FPP.Subcritical

/-! # Sharpness of Bernoulli bond percolation and the phase criterion

We prove the finite-size criterion by contradiction, adapting the
Duminil-Copin–Tassion argument. Independent sparse layers replace
differentiation with respect to the bond probability. The number of
layers may depend on the box, but the resulting lower bound does not.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Explore

theorem escape_antitone : Antitone escape := by
  rintro m n hmn w ⟨z,hz,h⟩
  exact ⟨z,hmn.trans_lt hz,h⟩

theorem iInter_escape : ⋂ n, escape n = infiniteCluster := by
  ext w
  rw [mem_iInter]
  constructor
  · intro h n
    obtain ⟨z,hz,hl⟩ := h n
    exact ⟨z,hz.le,hl⟩
  · intro h n
    obtain ⟨z,hz,hl⟩ := h (n+1)
    exact ⟨z,hz,hl⟩

theorem escape_tendsto (ν : ProbabilityMeasure ℝ≥0) :
    Tendsto (fun n ↦ (field ν).real (escape n)) atTop (𝓝 (theta (ν {0})).toReal) := by
  rw [← percolation_probability, ← iInter_escape]
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  exact tendsto_measure_iInter_atTop (fun n ↦ (escape_measurable n).nullMeasurableSet)
    escape_antitone ⟨0,measure_ne_top _ _⟩

theorem exists_layer (n : ℕ) {r : ℝ≥0} (hr : r ≤ 1) :
    ∃ (ρ : ProbabilityMeasure ℝ≥0) (k : ℕ), (k : ℝ≥0) * ρ {0} = r ∧
      (complexity n : ℝ) * ρ {0} ≤ 1/2 := by
  let k := 2 * complexity n + 1
  have hk : 1 ≤ k := by unfold k; omega
  have hkp : 0 < (k : ℝ≥0) := by exact_mod_cast (show 0 < k by omega)
  have hs : r / k ≤ 1 := by
    rw [div_le_iff₀ hkp, one_mul]
    exact hr.trans (by exact_mod_cast hk)
  refine ⟨bernoulli (r/k), k, ?_, ?_⟩
  · rw [bernoulli_zero hs, mul_div_cancel₀ _ hkp.ne']
  · rw [bernoulli_zero hs, NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc]
    have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    have hn : 2*(complexity n : ℝ) ≤ k := by
      exact_mod_cast (by unfold k; omega : 2*complexity n ≤ k)
    rw [div_le_div_iff₀ (by exact_mod_cast hkp : (0 : ℝ) < k) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (complexity n) (α := ℝ))]

/-- If every finite region has expected exit count at least one, any
strict increase of the opening probability produces an infinite cluster
with positive probability. -/
theorem LargeFlux.theta_lower {ν : ProbabilityMeasure ℝ≥0} (hf : LargeFlux ν)
    {q : ℝ≥0} (hνq : ν {0} ≤ q) (hq : q ≤ 1) :
    min (1/2 : ℝ) (((q : ℝ) - ν {0}) / 4) ≤ (theta q).toReal := by
  have hlim := escape_tendsto (bernoulli q)
  rw [bernoulli_zero hq] at hlim
  apply ge_of_tendsto' hlim
  intro n
  obtain ⟨ρ,k,hk,hs⟩ := exists_layer n (show q - ν {0} ≤ 1 from (tsub_le_self).trans hq)
  obtain ⟨σ,hσ,_,hesc⟩ := growth_steps n hf hs k
  have hσq : σ {0} ≤ bernoulli q {0} := by
    rw [bernoulli_zero hq]
    simpa only [hk, add_tsub_cancel_of_le hνq] using hσ
  have heq : (k : ℝ) * ρ {0} = (q : ℝ) - ν {0} := by
    rw [← NNReal.coe_sub hνq, ← hk, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← heq]
  exact hesc.trans ((escape_increasing n).le_of_zero_le (escape_measurable n) hσq)

theorem exists_small_flux {ν : ProbabilityMeasure ℝ≥0} (hν : ν {0} < bondThreshold) :
    ∃ K : Finset Vertex, (0 : Vertex) ∈ K ∧ flux ν K < 1 := by
  by_contra! hf
  obtain ⟨q,hq,hq'⟩ := exists_between hν
  have hp : 0 < (theta q).toReal := by
    have h₀ : (ν {0} : ℝ) < q := by exact_mod_cast hq
    apply lt_of_lt_of_le _ (LargeFlux.theta_lower hf hq.le (hq'.le.trans bondThreshold_le_one))
    exact lt_min (by norm_num) (div_pos (sub_pos.mpr h₀) (by norm_num))
  have ht : 0 < theta q := ENNReal.toReal_pos_iff.mp hp |>.1
  exact hq'.not_ge (csInf_le ⟨0,fun _ _ ↦ zero_le⟩ ht)

theorem subcritical_decay {ν : ProbabilityMeasure ℝ≥0} (hν : ν {0} < bondThreshold) :
    ∃ (r : ℝ) (L : ℕ), 0 ≤ r ∧ r < 1 ∧ 0 < L ∧
      ∀ k : ℕ, (field ν).real (escape (L*k)) ≤ r^k := by
  obtain ⟨K,hK,hf⟩ := exists_small_flux hν
  obtain ⟨L,hL,he⟩ := escape_decay ν hK hf
  exact ⟨_,L,flux_nonneg ν K,hf,hL,he⟩

end Explore

theorem positive_of_subcritical (ν : normalizedLaws) (hν : ν.val {0} < bondThreshold) :
    0 < timeConstant ν east := by
  obtain ⟨K,hK,hf⟩ := Explore.exists_small_flux hν
  exact Explore.positive_of_small_flux ν hK hf

theorem positive_iff_subcritical (ν : normalizedLaws) :
    0 < timeConstant ν east ↔ ν.val {0} < bondThreshold :=
  ⟨subcritical_of_positive ν,positive_of_subcritical ν⟩

theorem planeTime_pos (ν : normalizedLaws) (hν : ν.val {0} < bondThreshold)
    {x : Plane} (hx : x ≠ 0) : 0 < planeTime ν x :=
  (mul_pos (positive_of_subcritical ν hν) (norm_pos_iff.mpr hx)).trans_le (planeTime_lower ν x)

theorem planeTime_zero_iff_critical_or_above (ν : normalizedLaws) :
    (∀ x, planeTime ν x = 0) ↔ bondThreshold ≤ ν.val {0} := by
  refine ⟨fun h ↦ le_of_not_gt fun hp ↦ ?_,planeTime_eq_zero_of_supercritical ν⟩
  exact (positive_of_subcritical ν hp).ne' ((planeTime_point ν east).symm.trans (h _))

end ProofAtlas.FPP.Lattice

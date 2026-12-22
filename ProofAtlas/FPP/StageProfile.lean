module

public import ProofAtlas.FPP.StageGap
public import ProofAtlas.FPP.LayerMetric

/-! # Quantitative stability of the gauge samples of a bounded stage -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

variable {F G : ℝ → ℝ} {a : ℝ} {v : Plane}

theorem time_factor (hf : Bounded F) (hg : Bounded G) (ha : 0 ≤ a)
    (h : ∀ t ≤ (1:ℝ), F t ≤ G t + a) (v : Plane) :
    lawTime (edgeLaw F) v ≤ (1+a) * lawTime (edgeLaw G) v := by
  have hp : 0 < 1+a := by positivity
  have hl : ∀ᵐ t ∂Rounding.uniform, (1+a).toNNReal⁻¹ * (F t).toNNReal ≤ (G t).toNNReal := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hp.le,
      Real.coe_toNNReal _ (hf.nonneg _), Real.coe_toNNReal _ (hg.nonneg _),inv_mul_le_iff₀ hp,
      add_mul,one_mul]
    exact (h t ht.2).trans (add_le_add_right (le_mul_of_one_le_right ha (hg.lower t)) _)
  have hc := lawTime_compare hf.meas.real_toNNReal hg.meas.real_toNNReal hf.law hg.law hl v
  rwa [NNReal.coe_inv,Real.coe_toNNReal _ hp.le,inv_mul_le_iff₀ hp] at hc

private theorem time_le_four (hf : Bounded F) (hu : ∀ t ≤ (1:ℝ), F t ≤ 2)
    (hv : ‖v‖ = 1) : lawTime (edgeLaw F) v ≤ 4 := by
  have hl : ∀ᵐ t ∂Rounding.uniform, (2:ℝ≥0)⁻¹ * (F t).toNNReal ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (hf.nonneg _), NNReal.coe_one,
      inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_one]
    exact hu t ht.2
  have hc := lawTime_compare hf.meas.real_toNNReal measurable_const hf.law
    (hasLaw_one Rounding.uniform) hl v
  rw [NNReal.coe_inv,NNReal.coe_ofNat,lawTime_unit,oneNorm] at hc
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  linarith [le_max_left |v.1| |v.2|,le_max_right |v.1| |v.2|]

theorem time_close (hf : Bounded F) (hg : Bounded G)
    (hu : ∀ t ≤ (1:ℝ), F t ≤ 2) (hu' : ∀ t ≤ (1:ℝ), G t ≤ 2) (ha : 0 ≤ a)
    (h : ∀ t ≤ (1:ℝ), |F t - G t| ≤ a) (hv : ‖v‖ = 1) :
    dist (lawTime (edgeLaw F) v) (lawTime (edgeLaw G) v) ≤ 4*a := by
  have h₁ := time_factor hf hg ha (fun t ht => by linarith [(abs_le.mp (h t ht)).2]) v
  have h₂ := time_factor hg hf ha (fun t ht => by linarith [(abs_le.mp (h t ht)).1]) v
  rw [Real.dist_eq,abs_le]
  constructor
  · linarith only [h₂,mul_le_mul_of_nonneg_left (time_le_four hf hu hv) ha]
  linarith only [h₁,mul_le_mul_of_nonneg_left (time_le_four hg hu' hv) ha]

theorem profile_close {d : ℕ} (hf : Bounded F) (hg : Bounded G)
    (hu : ∀ t ≤ (1:ℝ), F t ≤ 2) (hu' : ∀ t ≤ (1:ℝ), G t ≤ 2) (ha : 0 ≤ a)
    (h : ∀ t ≤ (1:ℝ), |F t - G t| ≤ a) {Y : Fin d → ℚ × ℚ}
    (hy : ∀ i, max |(Y i).1| |(Y i).2| = 1) :
    dist (fun i => lawTime (edgeLaw F) (Atoms.castPoint (Y i)))
      (fun i => lawTime (edgeLaw G) (Atoms.castPoint (Y i))) ≤ 4*a := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => time_close hf hg hu hu' ha h ?_
  rw [Atoms.castPoint,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  dsimp
  exact_mod_cast hy i

end ProofAtlas.FPP.Exclusion

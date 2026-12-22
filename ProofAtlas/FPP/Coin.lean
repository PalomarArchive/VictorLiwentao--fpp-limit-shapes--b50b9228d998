module

public import ProofAtlas.FPP.PolarDistance
public import ProofAtlas.FPP.TwoPoint
public import ProofAtlas.FPP.PathTilt

/-! # A concrete equal-mass two-point law and its polygonal approximations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

def fair : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure fair := by
  constructor
  rw [fair,Measure.smul_apply,Measure.count_univ,smul_eq_mul]
  simp
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem fair_singleton (i : Bool) : fair {i} = (2:ℝ≥0∞)⁻¹ := by simp [fair]

def ε : ℝ≥0 := 1/1024
def flipCost (i : Bool) : ℝ≥0 := if i then 1 + ε else 1

theorem flip_measurable : Measurable flipCost := measurable_of_finite _
theorem flip_bound (i : Bool) : flipCost i ∈ Icc 1 (1 + ε) := by
  cases i <;> simp [flipCost]

def coin : AdmissibleLaw := boundedLaw flip_measurable (ae_of_all fair flip_bound)
def coinRow : normalizedLaws :=
  ⟨scale coin.val (1/2),by
    change momentSq _ ≤ 1
    rw [momentSq_scale]
    have hb : ∀ᵐ x ∂coin.val.toMeasure, x ≤ 1 + ε :=
      (ae_map_iff flip_measurable.aemeasurable measurableSet_Iic).mpr
        (ae_of_all fair fun i => (flip_bound i).2)
    refine (mul_le_mul_right (momentSq_bounded hb) _).trans ?_
    rw [← ENNReal.coe_mul,← ENNReal.coe_one, ENNReal.coe_le_coe,← NNReal.coe_le_coe]
    norm_num [ε]⟩

theorem hasLaw_coin : HasLaw flipCost coin.val fair := ⟨flip_measurable.aemeasurable,rfl⟩

theorem hasLaw_coinRow : HasLaw (fun i => 1/2 * flipCost i) coinRow.val fair :=
  (scale_law coin.val (1/2)).hasLaw.comp hasLaw_coin

theorem coin_integral (f : ℝ≥0 → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂coin.val.toMeasure) = (f 1 + f (1+ε))/2 := by
  rw [← hasLaw_coin.integral_comp hf.aestronglyMeasurable,integral_fintype .of_finite]
  simp [Measure.real, fair_singleton,flipCost]
  ring

theorem coin_masses (x : ℝ≥0) :
    coin.val {x} = if x = 1 ∨ x = 1 + ε then 1/2 else 0 := by
  have he (x : ℝ≥0) : coin.val.toMeasure {x} = fair {i | flipCost i = x} :=
    (hasLaw_coin.measure_eq (p := fun y => y = x) (measurableSet_singleton _)).symm
  have hd : 1 ≠ 1 + ε := by norm_num [ε]
  simp only [ProbabilityMeasure.coeFn_def,he]
  split_ifs with hx
  · rcases hx with rfl | rfl
    · rw [show {i | flipCost i = 1} = {false} by ext i; cases i <;>
        simp [flipCost,hd.symm], fair_singleton, ENNReal.toNNReal_inv,
        show (2:ℝ≥0∞) = ↑(2:ℝ≥0) by norm_num, ENNReal.toNNReal_coe, one_div]
    · rw [show {i | flipCost i = 1 + ε} = {true} by ext i; cases i <;>
        simp [flipCost,hd], fair_singleton, ENNReal.toNNReal_inv,
        show (2:ℝ≥0∞) = ↑(2:ℝ≥0) by norm_num, ENNReal.toNNReal_coe, one_div]
  rw [show {i | flipCost i = x} = ∅ by
    ext i; cases i <;> simp [flipCost] <;> aesop, measure_empty]
  simp

theorem row_mass (x : ℝ≥0) : coinRow.val {x} = coin.val {2*x} := by
  change scale coin.val (1/2) {x} = _
  rw [scale,ProbabilityMeasure.map_apply coin.val (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext y
  simp only [mem_preimage,mem_singleton_iff]
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by norm_num),mul_comm]

theorem coin_rescale : coin.val = scale coinRow.val 2 := by
  change _ = scale (scale coin.val (1/2)) 2
  rw [scale_scale,show (2:ℝ≥0)*(1/2) = 1 by norm_num,scale_one]

theorem coin_isRow {n : ℕ} (hn : 0 < n) (hd : 2048 ∣ n) :
    Rounding.IsRow n coinRow := by
  obtain ⟨a,rfl⟩ := hd
  have hb := Nat.le_self_pow (by decide : 5 ≠ 0) (2048*a)
  constructor
  · have hm (i : Bool) : 1/2 * flipCost i ∈ Rounding.mesh (2048*a) := by
      let r := if i then 1025*a else 1024*a
      refine mem_iUnion₂.mpr ⟨r,Finset.mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,?_⟩
      · unfold r
        split <;> omega
      rw [mem_singleton_iff,eq_div_iff (by exact_mod_cast hn.ne')]
      cases i <;> norm_num [flipCost,ε,r] <;> ring
    have he := hasLaw_coinRow.measure_eq (p := fun x => x ∈ Rounding.mesh (2048*a))
      (Rounding.mesh_measurable _)
    exact he.symm.trans (by rw [show {i | 1/2 * flipCost i ∈ Rounding.mesh (2048*a)} =
      univ from eq_univ_of_forall hm,measure_univ])
  intro i _
  rw [row_mass,coin_masses]
  split
  · refine ⟨1024 * a * (2048 * a)^7,?_⟩
    rw [eq_div_iff (pow_ne_zero 8 (by exact_mod_cast hn.ne'))]
    push_cast
    ring
  exact ⟨0,by simp⟩

def coinBody : Set Plane := limitShape coin

theorem coin_polar : polarBody coinBody = (2:ℝ) • timePolar coinRow := by
  simpa [coinBody] using polar_of_scale coin coinRow (by norm_num : (0:ℝ≥0) < 2) coin_rescale

theorem coin_error (k : ℕ) (hd : 2048 ∣ k+1) :
    d₁ (polarBody coinBody) ((2:ℝ) • polygon coinRow (k+1)) ≤ 2 * (eta k : ℝ) := by
  have h := polygon_error (polarBody coinBody) (by norm_num : (0:ℝ) ≤ 2) k
    ⟨coinRow,coin_isRow (Nat.succ_pos k) hd⟩ coinRow
      (fun _ => ⟨le_rfl,planeTime_le_upper ..⟩)
  rw [errorRat_eq,← coin_polar,show d₁ (polarBody coinBody) (polarBody coinBody) = 0 by
    simp [d₁], sub_zero] at h
  exact (le_abs_self _).trans h

theorem coin_converges :
    Tendsto (fun j : ℕ => d₁ (polarBody coinBody) ((2:ℝ) • polygon coinRow (2048*(j+1))))
      atTop (𝓝 0) := by
  let k (j : ℕ) := 2048*(j+1)-1
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ k j by unfold k; omega) tendsto_id
  have hb : Tendsto (fun j => 2 * (eta (k j) : ℝ)) atTop (𝓝 0) := by
    simpa using (eta_tendsto.comp ht).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => Metric.hausdorffDist_nonneg) ?_
  intro j
  have he : k j + 1 = 2048 * (j+1) := by unfold k; omega
  dsimp only
  rw [← he]
  exact coin_error _ (by rw [he]; exact dvd_mul_right _ _)

end Examples

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.Thresholds
public import ProofAtlas.FPP.Scales

/-!
# Bounded edge functions on the unit interval

Use real-valued functions for the affine perturbations and push forward
uniform measure after converting to nonnegative reals. The comparison
theorems below are for the actual lattice time constant.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Interpolation
open ProofAtlas.FPP.Lattice

structure Bounded (X : ℝ → ℝ) : Prop where
  meas : Measurable X
  lower : ∀ t, 1 ≤ X t
  upper : ∃ M : ℝ, ∀ t, X t ≤ M

variable {X Y Z : ℝ → ℝ} {s : ℝ} {p : ℝ≥0}

def edgeLaw (X : ℝ → ℝ) : AdmissibleLaw := by
  classical
  exact if h : Bounded X then
    boundedLaw (P := Rounding.uniform) (M := h.upper.choose.toNNReal) h.meas.real_toNNReal
      (ae_of_all _ fun t ↦ ⟨Real.one_le_toNNReal.mpr (h.lower t),
        Real.toNNReal_le_toNNReal (h.upper.choose_spec t)⟩)
    else unitEdgeLaw

def sample (X : ℝ → ℝ) (s : ℝ) : ℝ := lawTime (edgeLaw X) (diamondPoint s)

theorem Bounded.law (h : Bounded X) :
    HasLaw (fun t ↦ (X t).toNNReal) (edgeLaw X).val Rounding.uniform := by
  rw [edgeLaw, dite_eq_left h]
  exact hasLaw_bounded _ _

theorem Bounded.nonneg (h : Bounded X) (t : ℝ) : 0 ≤ X t := zero_le_one.trans (h.lower t)

theorem Bounded.atom (h : Bounded X) (hp : p ≤ 1)
    (ha : ∀ t ≤ (1:ℝ), X t = 1 ↔ t ≤ (p : ℝ)) : (edgeLaw X).val {1} = p := by
  apply ENNReal.coe_inj.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← h.law.map_eq,
    Measure.map_apply h.meas.real_toNNReal (measurableSet_singleton _),
    ← Rounding.uniform_le hp]
  apply measure_congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with t ht
  simp only [mem_preimage, mem_singleton_iff, Real.toNNReal_eq_one, mem_Iic, ha t ht.2]

theorem Bounded.contact (h : Bounded X) (hs : s ∈ Icc (0:ℝ) 1) (hp : p ≤ 1)
    (ha : ∀ t ≤ (1:ℝ), X t = 1 ↔ t ≤ (p : ℝ)) :
    sample X s = 1 ↔ contactThreshold s ≤ p := by
  obtain ⟨M,hM⟩ := h.upper
  have hm : ∀ᵐ t ∂Rounding.uniform, (X t).toNNReal ∈ Icc 1 M.toNNReal :=
    ae_of_all _ fun t ↦ ⟨Real.one_le_toNNReal.mpr (h.lower t),
      Real.toNNReal_le_toNNReal (hM t)⟩
  rw [sample, contact_iff_twoPoint h.meas.real_toNNReal h.law hs hm, h.atom hp ha,
    twoPoint_contact_iff hs]

theorem Bounded.sample_ge_one (h : Bounded X) (hs : s ∈ Icc (0:ℝ) 1) :
    1 ≤ sample X s :=
  one_le_lawTime h.meas.real_toNNReal h.law
    (ae_of_all _ fun t ↦ Real.one_le_toNNReal.mpr (h.lower t)) hs

theorem Bounded.sample_mono (h : Bounded X) (k : Bounded Y) (hle : X ≤ Y) (s : ℝ) :
    sample X s ≤ sample Y s :=
  lawTime_mono h.meas.real_toNNReal k.meas.real_toNNReal h.law k.law
    (ae_of_all _ fun t ↦ Real.toNNReal_le_toNNReal (hle t)) _

theorem Bounded.sample_weighted (h : Bounded X) (k : Bounded Y) (l : Bounded Z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ t, a*X t + b*Y t ≤ Z t) (s : ℝ) :
    a*sample X s + b*sample Y s ≤ sample Z s := by
  have hl : ∀ᵐ t ∂Rounding.uniform,
      a.toNNReal*(X t).toNNReal + b.toNNReal*(Y t).toNNReal ≤ (Z t).toNNReal := by
    refine ae_of_all _ fun t ↦ NNReal.coe_le_coe.mp ?_
    simpa only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ hb, Real.coe_toNNReal _ (h.nonneg t),
      Real.coe_toNNReal _ (k.nonneg t), Real.coe_toNNReal _ (l.nonneg t)] using hle t
  simpa only [sample, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using
    lawTime_weighted h.meas.real_toNNReal k.meas.real_toNNReal l.meas.real_toNNReal
      h.law k.law l.law hl (diamondPoint s)

theorem Bounded.sample_compare (h : Bounded X) (k : Bounded Y) {a : ℝ} (ha : 0 < a)
    (hle : ∀ t, X t ≤ a*Y t) (s : ℝ) : sample X s ≤ a*sample Y s := by
  have hv := h.sample_weighted h k (inv_nonneg.mpr ha.le) (by norm_num : (0:ℝ) ≤ 0)
    (fun t ↦ by rw [zero_mul,add_zero]; exact (inv_mul_le_iff₀ ha).mpr (hle t)) s
  rwa [zero_mul, add_zero, inv_mul_le_iff₀ ha] at hv

theorem Bounded.sample_increase (h : Bounded X) (k : Bounded Y) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ t, X t ≤ Y t + d) (s : ℝ) : sample X s ≤ (1+d)*sample Y s := by
  apply h.sample_compare k (by positivity) _ s
  intro t
  rw [add_mul, one_mul]
  exact (hle t).trans (add_le_add_right (le_mul_of_one_le_right hd (k.lower t)) _)

theorem Bounded.sample_le (h : Bounded X) (hs : s ∈ Icc (0:ℝ) 1)
    {M : ℝ} (hM : ∀ t, X t ≤ M) : sample X s ≤ M := by
  have hu : Bounded (fun _ ↦ 1) := ⟨measurable_const,fun _ ↦ le_rfl,1,fun _ ↦ le_rfl⟩
  have hc := (hu.contact hs (le_refl 1) (fun t ht ↦ by simp [ht])).mpr
    (contactThreshold_le_one hs)
  have hm : 0 < M := zero_lt_one.trans_le ((h.lower 0).trans (hM 0))
  simpa only [hc,mul_one] using h.sample_compare hu hm (fun t ↦ by simpa using hM t) s

theorem Bounded.support (h : Bounded X) {M : ℝ} (hM : ∀ t, X t ≤ M) :
    ∀ᵐ x ∂(edgeLaw X).val.toMeasure, x ∈ Icc 1 M.toNNReal :=
  (h.law.ae_iff (measurableSet_setOfPred.mp measurableSet_Icc)).mp
    (ae_of_all _ fun t ↦ ⟨Real.one_le_toNNReal.mpr (h.lower t),
      Real.toNNReal_le_toNNReal (hM t)⟩)

end ProofAtlas.FPP.Interpolation

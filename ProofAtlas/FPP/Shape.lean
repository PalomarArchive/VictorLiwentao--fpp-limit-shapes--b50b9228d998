module

public import ProofAtlas.FPP.Tables
public import ProofAtlas.FPP.Subcritical

/-!
# Rescaling of admissible laws and the actual passage-time ball

A law has the original two hypotheses. In particular, membership in the
class is stated using the bond threshold, without an extra assumption
on its time constant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

abbrev AdmissibleLaw :=
  {ν : ProbabilityMeasure ℝ≥0 // momentSq ν ≠ ∞ ∧ ν {0} < bondThreshold}

def unitLaw (ν : AdmissibleLaw) : normalizedLaws :=
  normalize ν.val ν.property.1 (ν.property.2.trans_le bondThreshold_le_one)

def lawTime (ν : AdmissibleLaw) (u : Plane) : ℝ :=
  (momentScale ν.val : ℝ) * planeTime (unitLaw ν) u

def limitShape (ν : AdmissibleLaw) : Set Plane := {u | lawTime ν u ≤ 1}

theorem lawTime_nonneg (ν : AdmissibleLaw) (u : Plane) : 0 ≤ lawTime ν u :=
  mul_nonneg (NNReal.coe_nonneg _) (planeTime_nonneg _ _)

theorem lawTime_zero (ν : AdmissibleLaw) : lawTime ν 0 = 0 := by
  rw [lawTime, planeTime_zero, mul_zero]

@[fun_prop] theorem lawTime_continuous (ν : AdmissibleLaw) : Continuous (lawTime ν) :=
  continuous_const.mul (planeTime_continuous _)

theorem lawTime_smul (ν : AdmissibleLaw) (u : Plane) (a : ℝ) :
    lawTime ν (a • u) = |a| * lawTime ν u := by
  rw [lawTime, planeTime_smul, lawTime, mul_left_comm]

theorem zero_interior_limitShape (ν : AdmissibleLaw) : 0 ∈ interior (limitShape ν) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h : lawTime ν 0 < 1 := by rw [lawTime_zero]; exact zero_lt_one
  exact ((lawTime_continuous ν).continuousAt.eventually (gt_mem_nhds h)).mono
    (fun _ hv => le_of_lt hv)

/-- The time constant on all lattice rays is defined by the original law. -/
theorem tendsto_lawTime (ν : AdmissibleLaw) (z : Vertex) :
    Tendsto (fun n : ℕ => (rawMean ν.val (n • z)).toReal / n) atTop
      (𝓝 (lawTime ν (point z))) := by
  rw [lawTime, planeTime_point]
  exact tendsto_rawMean_div ν.property.1 (ν.property.2.trans_le bondThreshold_le_one) z

theorem lawTime_scaled (ν : AdmissibleLaw) (ρ : normalizedLaws) {c : ℝ≥0} (hc : 0 < c)
    (he : ν.val = scale ρ.val c) (u : Plane) :
    lawTime ν u = (c : ℝ) * planeTime ρ u := by
  have hint (z : Vertex) : lawTime ν (point z) = (c : ℝ) * planeTime ρ (point z) := by
    rw [planeTime_point]
    apply tendsto_nhds_unique (tendsto_lawTime ν z)
    refine ((tendsto_meanTime_div ρ z).const_mul (c : ℝ)).congr fun n => ?_
    rw [he, rawMean_scale _ hc, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
    rfl
  apply tendsto_nhds_unique ((lawTime_continuous ν).continuousAt.tendsto.comp (tendsto_location u))
  refine ((((planeTime_continuous ρ).tendsto _).comp (tendsto_location u)).const_mul
    (c : ℝ)).congr fun n => ?_
  simp only [Function.comp_apply, location, lawTime_smul, planeTime_smul, hint, mul_left_comm]

/-- Reciprocal radial data appearing in the sparse forms. -/
def radial (K : Set Plane) (x : Direction) := 1 / ProofAtlas.FPP.radius K x

variable {K : Set Plane}

theorem limitShape_iff_radial (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (ν : AdmissibleLaw) :
    limitShape ν = K ↔ ∀ x : Direction, radial K x = lawTime ν x.val := by
  have hm (y : Plane) : gauge K y ≤ 1 ↔ y ∈ K := by
    rw [gauge_le_one_iff_mem_closure hc (mem_interior_iff_mem_nhds.mp ho),
      hk.isClosed.closure_eq]
  constructor
  · intro h x
    rw [radial, reciprocal_radius hk hc ho]
    have hit (a : ℝ) (ha : 0 < a) :
        gauge K x.val ≤ a ↔ lawTime ν x.val ≤ a := by
      have he : gauge K (a⁻¹ • x.val) ≤ 1 ↔ lawTime ν (a⁻¹ • x.val) ≤ 1 := by
        rw [hm, ← h]
        rfl
      rw [gauge_smul_of_nonneg (inv_pos.mpr ha).le, smul_eq_mul, lawTime_smul,
        abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, inv_mul_le_iff₀ ha, mul_one] at he
      exact he
    have hp : 0 < gauge K x.val := by
      rw [← reciprocal_radius hk hc ho]
      exact reciprocal_radius_pos hk hc ho _
    refine le_antisymm ?_ ((hit _ hp).mp le_rfl)
    by_contra! hh
    obtain ⟨a, ha, ha'⟩ := exists_between hh
    exact ha'.not_ge ((hit a ((lawTime_nonneg _ _).trans_lt ha)).mpr ha.le)
  · intro h
    have he (y : Plane) : gauge K y = lawTime ν y := by
      by_cases hy : y = 0
      · simp [hy, lawTime_zero]
      have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let x : Direction := ⟨‖y‖⁻¹ • y, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
      have hx := h x
      rw [radial, reciprocal_radius hk hc ho] at hx
      change gauge K (‖y‖⁻¹ • y) = lawTime ν (‖y‖⁻¹ • y) at hx
      rw [gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, lawTime_smul,
        abs_of_pos (inv_pos.mpr hp)] at hx
      exact mul_left_cancel₀ (inv_ne_zero hp.ne') hx
    ext y
    rw [← hm, he]
    rfl

/-- Every scale fitting a positive radial profile comes from an admissible
law, whose actual four-sample moment scale is no larger. -/
theorem admissible_of_scale (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    {a : ℝ} (ha : a ∈ scales profile (radial K)) :
    ∃ ν : AdmissibleLaw, limitShape ν = K ∧ (momentScale ν.val : ℝ) ≤ a := by
  obtain ⟨ha,ρ,hρ⟩ := ha
  have hp : 0 < a * profile ρ eastDirection :=
    (hρ eastDirection) ▸ (show 0 < radial K eastDirection from reciprocal_radius_pos hk hc ho _)
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by simp [← h] at hp
  have hpos := pos_of_mul_pos_right hp ha
  have he : 0 < timeConstant ρ east := by
    rw [← planeTime_point]
    simpa [profile, eastDirection, point, east] using hpos
  let c : ℝ≥0 := ⟨a,ha⟩
  have hc' : 0 < c := ha'
  let ν : AdmissibleLaw := ⟨scale ρ.val c, scale_momentSq_finite ρ c, by
    rw [scale_zero_mass _ hc']
    exact subcritical_of_positive ρ he⟩
  refine ⟨ν, (limitShape_iff_radial hk hc ho ν).mpr fun x => ?_, ?_⟩
  · rw [hρ, lawTime_scaled ν ρ hc' rfl]
    rfl
  · exact NNReal.coe_le_coe.mpr (scale_momentScale_le ρ c)

theorem scale_of_admissible (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    {ν : AdmissibleLaw} (hν : limitShape ν = K) :
    (momentScale ν.val : ℝ) ∈ scales profile (radial K) :=
  ⟨NNReal.coe_nonneg _, unitLaw ν, (limitShape_iff_radial hk hc ho ν).mp hν⟩

end ProofAtlas.FPP.Lattice

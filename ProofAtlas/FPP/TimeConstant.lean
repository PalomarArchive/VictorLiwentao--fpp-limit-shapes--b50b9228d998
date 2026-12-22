module

public import ProofAtlas.FPP.Detours
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Extending the deterministic time constant to real vectors
The lattice time constant is defined by normalized expectations. This file
constructs its continuous extension and proves the second inequality in (2.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice


abbrev Plane := ℝ × ℝ

/-- Real coordinates of a lattice point. -/
def point (z : Vertex) : Plane := (z.1, z.2)

theorem point_add (x y : Vertex) : point (x+y) = point x + point y := by
  simp [point]

theorem point_neg (x : Vertex) : point (-x) = -point x := by
  simp [point]

theorem point_sub (x y : Vertex) : point (x-y) = point x - point y := by
  simp [point]

theorem point_nsmul (z : Vertex) (n : ℕ) :
    point (n • z) = (n : ℝ) • point z := by
  ext <;> simp [point, nsmul_eq_mul]

theorem point_norm (z : Vertex) : ‖point z‖ = (radius z : ℝ) := by
  have h (a : ℤ) : |(a : ℝ)| = a.natAbs := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold point radius
  rw [Prod.norm_def, Nat.cast_max, Real.norm_eq_abs, Real.norm_eq_abs, h, h]

theorem point_dist (x y : Vertex) : dist (point x) (point y) = (radius (x-y) : ℝ) := by
  rw [dist_eq_norm, ← point_sub, point_norm]

abbrev Sample := Vertex × ℕ+

/-- Rational point with positive common denominator. -/
def location (s : Sample) : Plane :=
  ((s.2 : ℕ) : ℝ)⁻¹ • point s.1

def sampleTime (ν : normalizedLaws) (s : Sample) : ℝ :=
  timeConstant ν s.1 / ↑(s.2 : ℕ)

theorem sampleTime_nonneg (ν : normalizedLaws) (s : Sample) : 0 ≤ sampleTime ν s :=
  div_nonneg (timeConstant_nonneg ν _) (Nat.cast_nonneg _)

theorem sampleTime_le (ν : normalizedLaws) (s t : Sample) :
    sampleTime ν s - sampleTime ν t ≤ 1458 * dist (location s) (location t) := by
  obtain ⟨x, m⟩ := s
  obtain ⟨y, n⟩ := t
  have hm : 0 < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.pos
  have hn : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  have h := le_trans (le_abs_self _)
    (timeConstant_lipschitz ν ((n : ℕ) • x) ((m : ℕ) • y))
  rw [timeConstant_nsmul, timeConstant_nsmul, ← point_dist, point_nsmul, point_nsmul] at h
  have hdist : dist (location (x,m)) (location (y,n)) =
      (((m : ℕ) : ℝ) * ((n : ℕ) : ℝ))⁻¹ *
        dist (((n : ℕ) : ℝ) • point x) (((m : ℕ) : ℝ) • point y) := by
    let a := (((m : ℕ) : ℝ) * ((n : ℕ) : ℝ))⁻¹
    have ha : ‖a‖ = a := by rw [Real.norm_eq_abs, abs_of_pos (by unfold a; positivity)]
    change _ = a * _
    rw [← ha, ← dist_smul₀, smul_smul, smul_smul]
    simp only [location]
    congr 2 <;> unfold a <;> field_simp
  rw [hdist]
  simp only [sampleTime]
  field_simp
  linarith

/-- McShane's formula applied to all rescaled integer vectors. -/
def envelope (ν : normalizedLaws) (x : Plane) (s : Sample) : ℝ :=
  sampleTime ν s + 1458 * dist x (location s)

def planeTime (ν : normalizedLaws) (x : Plane) : ℝ :=
  sInf (range (envelope ν x))

theorem envelope_nonneg (ν : normalizedLaws) (x : Plane) (s : Sample) :
    0 ≤ envelope ν x s :=
  add_nonneg (sampleTime_nonneg ν s) (mul_nonneg (by norm_num) dist_nonneg)

theorem planeTime_nonneg (ν : normalizedLaws) (x : Plane) : 0 ≤ planeTime ν x := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s, rfl⟩
  exact envelope_nonneg _ _ _

theorem planeTime_le (ν : normalizedLaws) (x : Plane) (s : Sample) :
    planeTime ν x ≤ envelope ν x s := by
  apply csInf_le _ (mem_range_self s)
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact envelope_nonneg _ _ _

theorem planeTime_location (ν : normalizedLaws) (s : Sample) :
    planeTime ν (location s) = sampleTime ν s := by
  refine le_antisymm (by simpa [envelope] using planeTime_le ν (location s) s) ?_
  apply le_csInf (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  rw [envelope, add_comm]
  exact sub_le_iff_le_add.mp (sampleTime_le _ _ _)

theorem planeTime_point (ν : normalizedLaws) (z : Vertex) :
    planeTime ν (point z) = timeConstant ν z := by
  simpa [location, sampleTime] using planeTime_location ν (z, 1)

theorem planeTime_sub_le (ν : normalizedLaws) (x y : Plane) :
    planeTime ν x - 1458 * dist x y ≤ planeTime ν y := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s, rfl⟩
  have h := planeTime_le ν x s
  unfold envelope at h ⊢
  linarith [dist_triangle x y (location s)]

theorem planeTime_lipschitz (ν : normalizedLaws) (x y : Plane) :
    |planeTime ν x - planeTime ν y| ≤ 1458 * dist x y := by
  have h := planeTime_sub_le ν y x
  rw [dist_comm] at h
  rw [abs_sub_le_iff]
  constructor <;> linarith [planeTime_sub_le ν x y]

@[fun_prop] theorem planeTime_continuous (ν : normalizedLaws) : Continuous (planeTime ν) := by
  apply LipschitzWith.continuous (K := 1458)
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    simpa using planeTime_lipschitz ν x y

def approximation (x : Plane) (n : ℕ) : Sample :=
  ((⌊((n : ℝ)+1) * x.1⌋, ⌊((n : ℝ)+1) * x.2⌋), n.succPNat)

theorem approximation_error (x : Plane) (n : ℕ) :
    dist (location (approximation x n)) x ≤ 1 / ((n : ℝ) + 1) := by
  have hcoord (a : ℝ) : |((n : ℝ)+1)⁻¹ * (⌊((n : ℝ)+1) * a⌋ : ℝ) - a| ≤ 1 / ((n : ℝ)+1) := by
    have hp : 0 < (n : ℝ)+1 := by positivity
    rw [abs_le]
    constructor
    · field_simp
      linarith [Int.lt_floor_add_one (((n : ℝ)+1) * a)]
    · field_simp
      linarith [Int.floor_le (((n : ℝ)+1) * a)]
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  simp only [location, approximation, Prod.smul_fst, Prod.smul_snd, point, smul_eq_mul,
    Nat.succPNat_coe, Nat.cast_succ]
  exact ⟨hcoord _, hcoord _⟩

theorem tendsto_location (x : Plane) :
    Tendsto (fun n ↦ location (approximation x n)) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (approximation_error x))

theorem planeTime_add_le (ν : normalizedLaws) (x y : Plane) :
    planeTime ν (x+y) ≤ planeTime ν x + planeTime ν y := by
  have hc := planeTime_continuous ν
  refine le_of_tendsto_of_tendsto'
    (hc.continuousAt.tendsto.comp ((tendsto_location x).add (tendsto_location y)))
    ((hc.continuousAt.tendsto.comp (tendsto_location x)).add
      (hc.continuousAt.tendsto.comp (tendsto_location y))) ?_
  intro n
  let u := (approximation x n).1
  let v := (approximation y n).1
  have h : location (approximation x n) + location (approximation y n) =
      location (u + v, n.succPNat) := by
    simp only [location, point_add, smul_add]
    rfl
  simp only [Function.comp_apply, h, planeTime_location]
  exact div_le_div_of_nonneg_right (timeConstant_add_le ν u v)
    (Nat.cast_nonneg (n+1)) |>.trans_eq (add_div _ _ _)

theorem planeTime_neg (ν : normalizedLaws) (x : Plane) :
    planeTime ν (-x) = planeTime ν x := by
  have hc := planeTime_continuous ν
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp (tendsto_location x).neg)
  refine (hc.continuousAt.tendsto.comp (tendsto_location x)).congr fun n ↦ ?_
  let s := approximation x n
  have h : -(location s) = location (-s.1, s.2) := by simp [location, point_neg]
  change planeTime ν (location s) = planeTime ν (-location s)
  rw [h, planeTime_location, planeTime_location]
  simp [sampleTime, timeConstant_neg]

theorem planeTime_natCast_smul (ν : normalizedLaws) (x : Plane) (m : ℕ) :
    planeTime ν ((m : ℝ) • x) = m * planeTime ν x := by
  have hc := planeTime_continuous ν
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp
    ((tendsto_location x).const_smul (m : ℝ)))
  refine ((hc.continuousAt.tendsto.comp (tendsto_location x)).const_mul (m : ℝ)).congr fun n ↦ ?_
  let s := approximation x n
  have h : (m : ℝ) • location s = location (m • s.1, s.2) := by
    simp only [location, point_nsmul, smul_comm (m : ℝ)]
  change m * planeTime ν (location s) = planeTime ν ((m : ℝ) • location s)
  rw [h, planeTime_location, planeTime_location]
  simp only [sampleTime, timeConstant_nsmul, mul_div_assoc]

theorem planeTime_intCast_smul (ν : normalizedLaws) (x : Plane) (a : ℤ) :
    planeTime ν ((a : ℝ) • x) = |(a : ℝ)| * planeTime ν x := by
  rcases Int.natAbs_eq_iff.mp (show a.natAbs = a.natAbs by rfl) with h | h
  · conv => lhs; rw [h]
    conv => rhs; rw [h]
    rw [Int.cast_natCast, planeTime_natCast_smul, abs_of_nonneg (Nat.cast_nonneg _)]
  · conv => lhs; rw [h]
    conv => rhs; rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_smul, planeTime_neg, abs_neg,
      planeTime_natCast_smul, abs_of_nonneg (Nat.cast_nonneg _)]

theorem planeTime_ratCast_smul (ν : normalizedLaws) (x : Plane) (q : ℚ) :
    planeTime ν ((q : ℝ) • x) = |(q : ℝ)| * planeTime ν x := by
  have hp : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  apply mul_left_cancel₀ hp.ne'
  rw [← planeTime_natCast_smul, smul_smul, Rat.cast_def, mul_div_cancel₀ _ hp.ne',
    planeTime_intCast_smul, abs_div, abs_of_pos hp, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem planeTime_smul (ν : normalizedLaws) (x : Plane) (a : ℝ) :
    planeTime ν (a • x) = |a| * planeTime ν x := by
  refine Rat.denseRange_cast.induction_on (p := fun r : ℝ ↦
    planeTime ν (r • x) = |r| * planeTime ν x) a ?_ (planeTime_ratCast_smul ν x)
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- Seminorm from the asymptotic mean on each lattice ray. -/
def timeSeminorm (ν : normalizedLaws) : Seminorm ℝ Plane :=
  Seminorm.of (planeTime ν) (planeTime_add_le ν)
    (fun a x ↦ by rw [Real.norm_eq_abs, planeTime_smul])

theorem planeTime_zero (ν : normalizedLaws) : planeTime ν 0 = 0 :=
  (timeSeminorm ν).map_zero'

theorem planeTime_le_norm (ν : normalizedLaws) (x : Plane) :
    planeTime ν x ≤ 1458 * ‖x‖ := by
  simpa [planeTime_zero, abs_of_nonneg (planeTime_nonneg ν x)] using
    planeTime_lipschitz ν x 0

theorem timeSeminorm_point (ν : normalizedLaws) (z : Vertex) :
    timeSeminorm ν (point z) = timeConstant ν z :=
  planeTime_point ν z

/-- The second inequality in (2.4) on every pair of real vectors. -/
theorem timeSeminorm_lipschitz (ν : normalizedLaws) (x y : Plane) :
    |timeSeminorm ν x - timeSeminorm ν y| ≤ 1458 * ‖x - y‖ := by
  rw [← dist_eq_norm]
  exact planeTime_lipschitz _ _ _

theorem planeTime_joint_upperSemicontinuous :
    UpperSemicontinuous (fun p : normalizedLaws × Plane ↦ planeTime p.1 p.2) := by
  intro p a ha
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_csInf_lt (range_nonempty _) ha
  have h0 : UpperSemicontinuous (fun ν ↦ sampleTime ν s) := by
    intro ν b hb
    have hp : 0 < ((s.2 : ℕ) : ℝ) := Nat.cast_pos.mpr s.2.pos
    exact ((timeConstant_upperSemicontinuous s.1) ν (b * ↑(s.2 : ℕ))
      ((div_lt_iff₀ hp).mp hb)).mono fun _ h ↦ (div_lt_iff₀ hp).mpr h
  have h1 : UpperSemicontinuous (fun p : normalizedLaws × Plane ↦
      envelope p.1 p.2 s) := (h0.comp continuous_fst).add
    (Continuous.upperSemicontinuous (by fun_prop))
  exact (h1 p a hs).mono fun _ h ↦ (planeTime_le _ _ _).trans_lt h

/-- Finite-graph upper bound at an arbitrary sample point. This is the
entry before adding the one-sided discretization error in (2.6). -/
def rawUpper (ν : normalizedLaws) (x : Plane) (s : Sample) (b : ℕ) : ℝ :=
  finiteMean b s.1 ν / ↑(s.2 : ℕ) + 1458 * dist x (location s)

theorem planeTime_le_rawUpper (ν : normalizedLaws) (x : Plane) (s : Sample) {b : ℕ}
    (hb : radius s.1 + 2 ≤ b) :
    planeTime ν x ≤ rawUpper ν x s b := by
  refine (planeTime_le ν x s).trans ?_
  exact add_le_add_left (div_le_div_of_nonneg_right
    ((timeConstant_le_meanTime _ _).trans (meanTime_le_finiteMean ν hb)) (Nat.cast_nonneg _)) _

theorem rawUpper_continuous (s : Sample) {b : ℕ} (hb : radius s.1 + 2 ≤ b) :
    Continuous (fun p : normalizedLaws × Plane ↦ rawUpper p.1 p.2 s b) := by
  unfold rawUpper
  exact (((finiteMean_continuous hb).comp continuous_fst).div_const _).add (by fun_prop)

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.BlockEvent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # An exponential estimate for almost perfect oriented paths
A negative first derivative controls the finite sum for perfect strips.
The extra charge on an imperfect strip pays for every possible positive
integer excess by a telescoping exponential sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

open Real (exp)

theorem integral_right (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) (f : ℤ → ℝ) :
    (∫ w, f (right n B w) ∂field ν) =
      ∑ r ∈ positions n B, (field ν).real (atRight n B r) * f r := by
  let g (r : ℤ) := (atRight n B r).indicator (fun _ ↦ f r)
  have he (w : Environment) : f (right n B w) = ∑ r ∈ positions n B, g r w := by
    rw [Finset.sum_eq_single_of_mem (right n B w) (right_mem ..)]
    · exact (indicator_of_mem (show w ∈ atRight n B (right n B w) from rfl) (fun _ ↦ f (right n B w))).symm
    · intro r _ hr
      exact indicator_of_notMem (show w ∉ atRight n B r from fun h ↦ hr (Eq.symm h)) _
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ ↦ (integrable_const _).indicator (atRight_local n B r).1)]
  exact Finset.sum_congr rfl fun r _ ↦ integral_indicator_const _ (atRight_local n B r).1

def tilt (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) (c t : ℝ) : ℝ :=
  ∑ r ∈ positions n B, (field ν).real (atRight n B r) * exp (t * (2*r - n - c))

theorem tilt_zero (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) (c : ℝ) :
    tilt ν n B c 0 = 1 := by
  simpa [tilt] using (integral_right ν n B (fun _ ↦ 1)).symm

theorem tilt_deriv (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) (c : ℝ) :
    HasDerivAt (tilt ν n B c) ((∫ w, rightScore n B w ∂field ν) - c) 0 := by
  have he : (∫ w, rightScore n B w ∂field ν) - c =
      ∑ r ∈ positions n B, (field ν).real (atRight n B r) * (2*r - n - c) := by
    rw [← integral_right ν n B (fun r ↦ 2*(r:ℝ)-n-c)]
    simpa only [integral_const,probReal_univ,one_smul,rightScore] using
      (integral_sub (rightScore_integrable ν n B) (integrable_const c)).symm
  rw [he]
  unfold tilt
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (2*(i:ℝ)-n-c)).exp).const_mul
    ((field ν).real (atRight n B i)))

theorem tilt_lt_one {ν : ProbabilityMeasure ℝ≥0} {n B : ℕ} {c : ℝ}
    (h : (∫ w, rightScore n B w ∂field ν) < c) :
    ∃ t : ℝ, 0 < t ∧ tilt ν n B c t < 1 := by
  have hlim := (tilt_deriv ν n B c).tendsto_slope_zero_right
  obtain ⟨t,ht,hneg⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (hlim.eventually_lt_const (sub_neg.mpr h))).exists
  have hp : 0 < t := ht
  rw [smul_eq_mul,zero_add,tilt_zero] at hneg
  exact ⟨t,hp,sub_neg.mp (neg_of_mul_neg_right hneg (inv_pos.mpr hp).le)⟩

theorem charge_bound (d : ℝ) (k : ℕ) :
    (exp d - 1) * (∑ e ∈ Finset.Icc 1 k, exp (-d * e)) + exp (-d * k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) by
      ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.cast_succ]
    have h : exp d * exp (-d * (k+1)) = exp (-d * k) := by rw [← Real.exp_add]; ring_nf
    linarith only [ih,h]

def badTilt (n : ℕ) (c t γ : ℝ) (e : ℕ) : ℝ :=
  exp (t * (n + 2*e - c) - γ * e)

theorem exists_tilt {ν : ProbabilityMeasure ℝ≥0} {n B : ℕ} {c : ℝ}
    (h : (∫ w, rightScore n B w ∂field ν) < c) :
    ∃ t γ : ℝ, 0 < t ∧ 2*t < γ ∧
      ∀ k : ℕ, tilt ν n B c t + ∑ e ∈ Finset.Icc 1 k, badTilt n c t γ e ≤ 1 := by
  obtain ⟨t,ht,he⟩ := tilt_lt_one h
  let D := 1 - tilt ν n B c t
  let A := exp (t * ((n:ℝ)-c))
  have hD : 0 < D := sub_pos.mpr he
  have hA : 0 < A := Real.exp_pos _
  let d := A / D
  have hd : 0 < d := div_pos hA hD
  refine ⟨t,2*t+d,ht,lt_add_of_pos_right _ hd,fun k ↦ ?_⟩
  have hbad (e : ℕ) : badTilt n c t (2*t+d) e = A * exp (-d * e) := by
    unfold badTilt A
    rw [← Real.exp_add]
    ring_nf
  simp_rw [hbad]
  rw [← Finset.mul_sum, ← le_sub_iff_add_le']
  have h₁ := charge_bound d k
  have h₂ : d * (∑ e ∈ Finset.Icc 1 k, exp (-d * e)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (show d ≤ exp d - 1 by
      linarith [Real.add_one_le_exp d]) (by positivity)) ?_
    linarith [Real.exp_pos (-d*k)]
  rw [show d = A/D from rfl,div_mul_eq_mul_div,div_le_iff₀ hD,one_mul] at h₂
  exact h₂

def tail (n m k : ℕ) (q : ℤ) (c t γ : ℝ) : ℝ :=
  exp (t * ((n+c)*m - 2*q) + γ*k)

theorem fast_bound (ν : ProbabilityMeasure ℝ≥0) (n B : ℕ) {c t γ : ℝ} (ht : 0 < t)
    (hγ : 2*t < γ)
    (h : ∀ k : ℕ, tilt ν n B c t + ∑ e ∈ Finset.Icc 1 k, badTilt n c t γ e ≤ 1)
    (m k : ℕ) (q : ℤ) :
    prob ν n B m k q ≤ tail n m k q c t γ := by
  induction m generalizing k q with
  | zero =>
    by_cases hq : q ≤ k
    · refine le_trans ((measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ) ?_
      have hq' : (q : ℝ) ≤ k := by exact_mod_cast hq
      rw [tail,Real.one_le_exp_iff,Nat.cast_zero]
      nlinarith [mul_le_mul_of_nonneg_right hγ.le (Nat.cast_nonneg k (α := ℝ))]
    · simp [prob,fast,hq,tail,(Real.exp_pos _).le]
  | succ m ih =>
    refine le_trans (fast_step ν n B m k q) ?_
    let T := tail n (m+1) k q c t γ
    refine le_trans ?_ (mul_le_of_le_one_left (show 0 ≤ T from (Real.exp_pos _).le) (h k))
    rw [add_mul,tilt,Finset.sum_mul,Finset.sum_mul]
    apply add_le_add
    · refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      refine le_trans (ih k (q-r)) (le_of_eq ?_)
      unfold tail
      rw [← Real.exp_add]
      push_cast
      ring_nf
    · refine Finset.sum_le_sum fun e he ↦ le_trans (ih (k-e) (q-(n+e))) (le_of_eq ?_)
      unfold tail badTilt
      rw [← Real.exp_add,Nat.cast_sub (Finset.mem_Icc.mp he).2]
      push_cast
      ring_nf

end Oriented

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.Scaling
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# The compactified moments determine the probability law

Use the separating algebra of polynomials in the bounded coordinate
t / (1 + t) on the original nonnegative half-line. This also proves
uniqueness without constructing a probability measure at infinity.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Selection

open MeasureTheory Set BoundedContinuousFunction
open scoped NNReal

def transform : ℝ≥0 →ᵇ ℝ :=
  ofNormedAddCommGroup (fun t : ℝ≥0 => (t:ℝ) / (1 + t))
    (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) (fun _ => by positivity)) 1
    (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity))

theorem transform_mem (t : ℝ≥0) : transform t ∈ Icc (0:ℝ) 1 :=
  ⟨show 0 ≤ (t:ℝ)/(1+t) by positivity,
    show (t:ℝ)/(1+t) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem transform_injective : Function.Injective transform := by
  intro x y h
  change (x:ℝ)/(1+x) = (y:ℝ)/(1+y) at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  apply NNReal.eq
  linarith

/-- Entry i is the moment of order i+1. -/
def moment (ν : ProbabilityMeasure ℝ≥0) (i : ℕ) : ℝ :=
  ∫ t, transform t ^ (i+1) ∂ν.toMeasure

theorem moment_mem (ν : ProbabilityMeasure ℝ≥0) (i : ℕ) : moment ν i ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable (fun t => transform t ^ (i+1)) ν.toMeasure := by
    simpa only [← pow_apply] using (transform ^ (i+1)).integrable ν.toMeasure
  refine ⟨integral_nonneg fun t => pow_nonneg (transform_mem t).1 _,?_⟩
  exact (integral_mono hi (integrable_const 1)
    (fun t => pow_le_one₀ (transform_mem t).1 (transform_mem t).2)).trans_eq (by simp)

theorem moment_continuous (i : ℕ) :
    Continuous (fun ν : ProbabilityMeasure ℝ≥0 => moment ν i) := by
  simpa only [moment,pow_apply] using
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (transform ^ (i+1))

private def polynomials : StarSubalgebra ℝ (ℝ≥0 →ᵇ ℝ) :=
  ⟨(Polynomial.aeval (R:=ℝ) transform).range,by
    intro f hf
    have he : star f = f := by ext t; rw [star_apply,star_trivial]
    rwa [he]⟩

private theorem separates :
    (polynomials.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y h
  have hm : transform ∈ polynomials :=
    ⟨Polynomial.X,Polynomial.aeval_X _⟩
  exact ⟨transform,⟨_,StarSubalgebra.mem_map.mpr ⟨transform,hm,rfl⟩,rfl⟩,
    transform_injective.ne h⟩

theorem moment_injective : Function.Injective moment := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish separates
  rintro g ⟨p,rfl⟩
  change (∫ x, Polynomial.aeval transform p x ∂μ.toMeasure) =
    (∫ x, Polynomial.aeval transform p x ∂ν.toMeasure)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.aeval_add]
    simp only [BoundedContinuousFunction.add_apply]
    rw [integral_add (integrable _ _) (integrable _ _),
      integral_add (integrable _ _) (integrable _ _),hp,hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    simp only [mul_apply,BoundedContinuousFunction.algebraMap_apply,smul_eq_mul,mul_one,pow_apply]
    rw [integral_const_mul,integral_const_mul]
    cases n with
    | zero => simp
    | succ n => exact congrArg (a * ·) (congrFun h n)

end ProofAtlas.FPP.Lattice.Selection

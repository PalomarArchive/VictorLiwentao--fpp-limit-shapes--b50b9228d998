module

public import ProofAtlas.FPP.Computed

/-!
# A computable common modulus for changes of edge law

The chosen row supplies one graph whose upper bound for the original
law is within the finite error. Transfer this graph along the proposed
coupling, without composing two exceptional events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
open Rounding

theorem exists_close_graphBound (ν : normalizedLaws) (x : Direction) (k : ℕ) :
    1458 ≤ planeTime ν x.val + errorRat k ∨
      ∃ p ∈ graphs (k+1), graphBound ν x.val p.1 p.2 ≤ planeTime ν x.val + errorRat k := by
  let π : TableRow k := ⟨chosen ν (Nat.succ_pos k), chosen_isRow _ _⟩
  have hle : planeTime π.val x.val ≤ planeTime ν x.val :=
    coupled_mono (ν := ν) (π := π.val) measurable_fst (quantize_measurable ν.val _)
      measurePreserving_fst.hasLaw (row_law ν.val _)
      (Filter.Eventually.of_forall (quantize_le ν.val (Nat.succ_pos k))) _
  have hu : upper π.val x (k+1) ≤ planeTime ν x.val + errorRat k := by
    rw [errorRat_eq]
    linarith [lower_le_planeTime π.val x (k+1), gap_le_eta k π x]
  rcases upper_attained π.val x (k+1) with h | ⟨p,hp,h⟩
  · exact Or.inl (h ▸ hu)
  refine Or.inr ⟨p,hp,le_trans ?_ hu⟩
  rw [← h]
  have hpen := row_penalty (ν := ν) (π := π.val) measurable_fst
    (quantize_measurable ν.val _) measurePreserving_fst.hasLaw
    (row_law ν.val _) (Nat.succ_pos k) hp.1 hp.2.1 (quantize_bound ν (Nat.succ_pos k))
  unfold candidate graphBound
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν ρ : normalizedLaws} {X Y : Ω → ℝ≥0} {t : ℝ≥0}

private theorem count_mono {b n : ℕ} (hb : b ≤ n) : countFormula b ≤ countFormula n :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ hb)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)

private theorem coupled_one_side (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hpr : P {ω | Y ω + t < X ω} ≤ t) (k : ℕ) (x : Direction) :
    planeTime ν x.val - planeTime ρ x.val ≤
      errorRat k + (countFormula (k+1) : ℝ) * t +
        1458 * Real.sqrt ((countFormula (k+1) : ℝ) * t) := by
  let e := countFormula (k+1)
  let r := NNReal.sqrt ((e : ℝ≥0) * t)
  change _ ≤ (errorRat k : ℝ) + e * (t : ℝ) + 1458 * Real.sqrt ((e : ℝ) * t)
  have hr : (r : ℝ) = Real.sqrt ((e : ℝ) * t) := by simp [r]
  rw [← hr]
  have he : 0 ≤ (e : ℝ)*t := by positivity
  have hr' := NNReal.coe_nonneg r
  rcases exists_close_graphBound ρ x k with h | ⟨⟨z,b⟩, ⟨hz,hb,hbe⟩,h⟩
  · have hν := planeTime_le_norm ν x.val
    rw [x.property] at hν
    linarith
  have hcnt : countFormula b ≤ e := count_mono hbe
  have hpr' : ↑(countFormula b) * P {ω | Y ω + t < X ω} ≤ (↑r : ℝ≥0∞)^2 := by
    rw [← ENNReal.coe_pow, show r^2 = (e : ℝ≥0) * t from NNReal.sq_sqrt _, ENNReal.coe_mul,
      ENNReal.coe_natCast]
    exact mul_le_mul' (Nat.cast_le.mpr hcnt) hpr
  have hmean := coupled_mean_bound hX hY hlX hlY (show radius z + 2 ≤ b from hb) hpr'
  have hj : 1 ≤ (radius z : ℝ) := by exact_mod_cast (show 1 ≤ radius z from hz)
  have hcost : (countFormula b : ℝ) * t ≤ (e : ℝ) * t * radius z :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) (NNReal.coe_nonneg _)).trans
      (le_mul_of_one_le_right he hj)
  have hdiv : finiteMean b z ν / radius z ≤ finiteMean b z ρ / radius z +
      (e : ℝ) * t + 1458 * r := by
    have hj' : 0 < (radius z : ℝ) := zero_lt_one.trans_le hj
    rw [div_le_iff₀ hj', add_mul, add_mul, div_mul_cancel₀ _ hj'.ne']
    linarith
  have hν := planeTime_le_graphBound ν x.val z hz hb
  change graphBound ρ x.val z b ≤ _ at h
  unfold graphBound at hν h
  linarith

/-- Corollary 4.3 at every level. Any common probability space for the
two edge samples may be used. -/
theorem coupled_modulus (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hpr : P {ω | (t : ℝ) < |(X ω : ℝ) - Y ω|} ≤ t) (k : ℕ) (x : Direction) :
    |planeTime ν x.val - planeTime ρ x.val| ≤
      errorRat k + (countFormula (k+1) : ℝ) * t +
        1458 * Real.sqrt ((countFormula (k+1) : ℝ) * t) := by
  have ha : P {ω | Y ω + t < X ω} ≤ t := by
    refine le_trans (measure_mono fun ω h => ?_) hpr
    have hh : (Y ω : ℝ) + t < X ω := NNReal.coe_lt_coe.mpr h
    exact lt_of_lt_of_le (by linarith) (le_abs_self ((X ω : ℝ) - Y ω))
  have hb : P {ω | X ω + t < Y ω} ≤ t := by
    refine le_trans (measure_mono fun ω h => ?_) hpr
    have hh : (X ω : ℝ) + t < Y ω := NNReal.coe_lt_coe.mpr h
    exact lt_of_lt_of_le (by linarith) (neg_le_abs ((X ω : ℝ) - Y ω))
  rw [abs_sub_le_iff]
  exact ⟨coupled_one_side hX hY hlX hlY ha k x, coupled_one_side hY hX hlY hlX hb k x⟩

/-- A rational tolerance computed from the requested accuracy alone. -/
def couplingTolerance (ε : ℚ) (hε : 0 < ε) : ℚ :=
  min (ε/4) ((ε/(4*1458))^2) / countFormula (firstLevel (ε/2) (by positivity) + 1)

theorem couplingTolerance_pos (ε : ℚ) (hε : 0 < ε) :
    0 < couplingTolerance ε hε := by
  unfold couplingTolerance
  exact div_pos (by positivity) (Nat.cast_pos.mpr (countFormula_pos _ (Nat.succ_pos _)))

theorem computed_modulus (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hpr : P {ω | (t : ℝ) < |(X ω : ℝ) - Y ω|} ≤ t)
    (ε : ℚ) (hε : 0 < ε) (ht : (t : ℝ) ≤ (couplingTolerance ε hε : ℝ)) (x : Direction) :
    |planeTime ν x.val - planeTime ρ x.val| < (ε : ℝ) := by
  let k := firstLevel (ε/2) (by positivity)
  let e := countFormula (k+1)
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr (countFormula_pos _ (Nat.succ_pos _))
  have hε' : 0 < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hk : (errorRat k : ℝ) < (ε : ℝ)/2 := by
    exact_mod_cast firstLevel_spec (ε/2) (by positivity)
  unfold couplingTolerance at ht
  push_cast at ht
  have hprod := (le_div_iff₀ he).mp ht
  rw [mul_comm] at hprod
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity, (le_min_iff.mp hprod).2⟩
  refine (coupled_modulus hX hY hlX hlY hpr k x).trans_lt ?_
  change (errorRat k : ℝ) + e * (t : ℝ) + 1458 * Real.sqrt ((e : ℝ) * t) < _
  linarith [(le_min_iff.mp hprod).1]

end ProofAtlas.FPP.Lattice

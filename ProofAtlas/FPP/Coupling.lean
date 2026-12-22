module

public import ProofAtlas.FPP.CostStability

/-! # The upper bound for a coupled row

Tensor the given one-edge coupling and use the second moment of the original
passage time on the exceptional event. The two laws may have infinite means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν π : normalizedLaws} {X Y : Ω → ℝ≥0} {z : Vertex} {b n : ℕ}

/-- Hölder's inequality restricted to one measurable event. -/
theorem exceptional_cost {f : Ω → ℝ≥0∞} {B : Set Ω} {u v : ℝ≥0∞}
    (hf : Measurable f) (hB : MeasurableSet B)
    (hu : (∫⁻ ω, f ω ^ 2 ∂P) ≤ u ^ 2) (hv : P B ≤ v ^ 2) :
    (∫⁻ ω, B.indicator f ω ∂P) ≤ u * v := by
  let g : Ω → ℝ≥0∞ := B.indicator fun _ ↦ 1
  have hg : Measurable g := measurable_const.indicator hB
  have hg2 : (∫⁻ ω, g ω ^ 2 ∂P) ≤ v ^ 2 := by
    have h2 (ω : Ω) : g ω ^ 2 = g ω := by
      by_cases h : ω ∈ B <;> simp [g, h]
    simp_rw [h2]
    unfold g
    simpa only [lintegral_indicator hB, setLIntegral_const, one_mul] using hv
  have hm : B.indicator f = f * g := by
    ext ω
    by_cases h : ω ∈ B <;> simp [g,h]
  rw [hm]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at h
  have ht {a c : ℝ≥0∞} (ha : a ≤ c ^ 2) : a ^ (1 / 2 : ℝ) ≤ c := by
    refine (ENNReal.rpow_le_rpow ha (by positivity : 0 ≤ (1/2 : ℝ))).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact h.trans (mul_le_mul' (ht hu) (ht hg2))

/-- Coupled draws, one sample in Ω per unordered pair. -/
def draws (P : Measure Ω) : Measure (Bond → Ω) :=
  Measure.infinitePi fun _ : Bond ↦ P

variable [IsProbabilityMeasure P]

instance draws_probability : IsProbabilityMeasure (draws P) := by unfold draws; infer_instance

theorem field_law {ρ : ProbabilityMeasure ℝ≥0} (hX : Measurable X) (hlaw : HasLaw X ρ P) :
    HasLaw (fun ω : Bond → Ω ↦ X ∘ ω) (field ρ) (draws P) where
  aemeasurable := (measurable_pi_iff.mpr fun _ ↦ hX.comp (measurable_pi_apply _)).aemeasurable
  map_eq := by
    unfold draws field
    simpa only [hlaw.map_eq, Function.comp_def] using
      Measure.infinitePi_map_pi (fun _ : Bond ↦ P) (f := fun _ ↦ X) (fun _ ↦ hX)

def failedEdges (X Y : Ω → ℝ≥0) (b : ℕ) (d : ℝ≥0) : Set (Bond → Ω) :=
  ⋃ e ∈ boxEdges b, {ω | Y (ω e) + d < X (ω e)}

theorem failedEdges_measurable (hX : Measurable X) (hY : Measurable Y) (b : ℕ) (d : ℝ≥0) :
    MeasurableSet (failedEdges X Y b d) :=
  (boxEdges_finite b).measurableSet_biUnion fun _ _ ↦
    measurableSet_lt ((hY.comp (measurable_pi_apply _)).add_const _) (hX.comp (measurable_pi_apply _))

theorem failedEdges_measure (hX : Measurable X) (hY : Measurable Y) (b : ℕ) (d : ℝ≥0) :
    draws P (failedEdges X Y b d) ≤ ↑(countFormula b) * P {ω | Y ω + d < X ω} := by
  let bad (e : Bond) := {ω : Bond → Ω | Y (ω e) + d < X (ω e)}
  have hbad (e : Bond) : draws P (bad e) = P {ω | Y ω + d < X ω} :=
    (measurePreserving_eval_infinitePi (fun _ : Bond ↦ P) e).hasLaw.measure_eq
      (p := fun ω ↦ Y ω + d < X ω) (measurableSet_lt (hY.add_const _) hX)
  have h := measure_biUnion_finset_le (μ := draws P) (boxEdges_finite b).toFinset bad
  simp_rw [hbad] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (boxEdges_finite b),
    boxEdges_ncard] at h
  simp only [Set.Finite.mem_toFinset] at h
  exact h

/-- Compare the two box expectations for an arbitrary coupling. The error
probability bound is expressed as a square to avoid square roots. -/
theorem coupled_mean_bound (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P)
    (hb : radius z + 2 ≤ b) {d r : ℝ≥0}
    (hpr : ↑(countFormula b) * P {ω | Y ω + d < X ω} ≤ (↑r : ℝ≥0∞) ^ 2) :
    finiteMean b z ν ≤ finiteMean b z π +
      ↑(countFormula b) * ↑d + (1458 * ↑(radius z)) * ↑r := by
  let f (w : Bond → ℝ≥0) := (↑(boxTime b z w) : ℝ≥0∞)
  let g (ω : Bond → Ω) := f (X ∘ ω)
  let h (ω : Bond → Ω) := f (Y ∘ ω)
  let B := failedEdges X Y b d
  let c : ℝ≥0∞ := ↑(↑(countFormula b) * d)
  let k : ℝ≥0∞ := 1458 * ↑(radius z)
  have hf : Measurable f := (boxTime_continuous hb).measurable.coe_nnreal_ennreal
  have hg : Measurable g := hf.comp (measurable_pi_iff.mpr fun _ ↦ hX.comp (measurable_pi_apply _))
  have hh : Measurable h := hf.comp (measurable_pi_iff.mpr fun _ ↦ hY.comp (measurable_pi_apply _))
  have hpr' : draws P B ≤ (↑r : ℝ≥0∞) ^ 2 := (failedEdges_measure hX hY b d).trans hpr
  have hsq : (∫⁻ ω, g ω ^ 2 ∂draws P) ≤ k ^ 2 := by
    have hs := (field_law hX hlX).lintegral_comp (hf.pow_const (2 : ℕ)).aemeasurable
    have hroot := boxTime_secondMoment ν.property (field_eval ν.val) (field_indep ν.val) z hb
    simp only [ENNReal.coe_pow] at hroot
    exact hs.trans_le hroot
  have herr := exceptional_cost hg (failedEdges_measurable hX hY b d) hsq hpr'
  have hbound (ω : Bond → Ω) : g ω ≤ h ω + c + B.indicator g ω := by
    by_cases hmem : ω ∈ B
    · rw [Set.indicator_of_mem hmem]
      exact le_add_of_nonneg_left zero_le
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hw : ∀ e ∈ boxEdges b, X (ω e) ≤ Y (ω e) + d := by
        intro e he
        exact le_of_not_gt fun hlt ↦ hmem (mem_biUnion he hlt)
      have ht := ENNReal.coe_le_coe.mpr
        (boxTime_error (w := X ∘ ω) (v := Y ∘ ω) (a := d) hb hw)
      rw [ENNReal.coe_add] at ht
      exact ht
  have htotal : (∫⁻ w, f w ∂field ν.val) ≤ (∫⁻ w, f w ∂field π.val) + c + k * ↑r := by
    rw [← (field_law hX hlX).lintegral_comp hf.aemeasurable,
      ← (field_law hY hlY).lintegral_comp hf.aemeasurable]
    refine (lintegral_mono hbound).trans ?_
    rw [lintegral_add_left (hh.add_const c), lintegral_add_left hh, lintegral_const, measure_univ,
      mul_one]
    exact add_le_add_right herr _
  have hk : k ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  have htop : (∫⁻ w, f w ∂field π.val) ≠ ∞ :=
    ne_top_of_le_ne_top hk (boxTime_lintegral_le π hb)
  have hc : c ≠ ∞ := ENNReal.coe_ne_top
  have hr : k * ↑r ≠ ∞ := ENNReal.mul_ne_top hk ENNReal.coe_ne_top
  have hfin := ENNReal.add_ne_top.mpr ⟨htop,hc⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hr⟩) htotal
  rw [ENNReal.toReal_add hfin hr, ENNReal.toReal_add htop hc] at hreal
  rw [finiteMean_eq ν hb, finiteMean_eq π hb]
  simpa only [f, c, k, ENNReal.coe_toReal, ENNReal.toReal_mul, NNReal.coe_mul,
    NNReal.coe_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] using hreal

theorem row_penalty (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P) (hn : 0 < n)
    (hz : 0 < radius z) (hb : radius z + 2 ≤ b)
    (hpr : P {ω | Y ω + 1 / (n : ℝ≥0) < X ω} ≤ ↑((2 : ℝ≥0) / (n : ℝ≥0) ^ 2)) :
    finiteMean b z ν / ↑(radius z) ≤ finiteMean b z π / ↑(radius z) + penalty b n := by
  have hcnt := countFormula_pos b (by omega)
  have hpr' : ↑(countFormula b) * P {ω | Y ω + 1 / (n : ℝ≥0) < X ω} ≤
      (↑((2 : ℝ≥0) * countFormula b / (n : ℝ≥0)) : ℝ≥0∞) ^ 2 := by
    refine (mul_le_mul_right hpr _).trans ?_
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_pow, ENNReal.coe_le_coe,
      div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ zero_le
    rw [mul_comm]
    exact_mod_cast (show 2 * countFormula b ≤ (2 * countFormula b) ^ 2 from
      Nat.le_self_pow (by decide) _)
  have h := coupled_mean_bound hX hY hlX hlY hb hpr'
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] at h
  have hj : 1 ≤ (radius z : ℝ) := by exact_mod_cast hz
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hj' : 0 < (radius z : ℝ) := Nat.cast_pos.mpr hz
  rw [div_le_iff₀ hj', add_mul, div_mul_cancel₀ _ hj'.ne']
  refine h.trans ?_
  unfold penalty
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) (countFormula b))]

/-- The right half of (2.7) simultaneously over all observations for any
coupled pair of normalized laws obeying the error probability in (2.5). -/
theorem coupled_le_upper (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P) (hn : 0 < n)
    (hpr : P {ω | Y ω + 1 / (n : ℝ≥0) < X ω} ≤ ↑((2 : ℝ≥0) / (n : ℝ≥0) ^ 2))
    (x : Direction) : planeTime ν x.val ≤ upper π x n := by
  rcases upper_attained π x n with h | ⟨p, hp, h⟩
  · rw [h]
    simpa [x.property] using planeTime_le_norm ν x.val
  · rw [← h]
    have hpen := row_penalty hX hY hlX hlY hn hp.1 hp.2.1 hpr
    refine (planeTime_le_graphBound ν x.val _ hp.1 hp.2.1).trans ?_
    unfold candidate graphBound
    linarith

theorem coupled_mean_mono (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P) (hord : Y ≤ᵐ[P] X)
    (z : Vertex) : meanTime π z ≤ meanTime ν z := by
  refine le_of_tendsto_of_tendsto' (tendsto_finiteMean π z) (tendsto_finiteMean ν z) ?_
  intro k
  have hb : radius z + 2 ≤ radius z + 2 + k := by omega
  have hpr : ↑(countFormula (radius z + 2 + k)) * P {ω | X ω + 0 < Y ω} ≤
      (↑(0 : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    have heq : P {ω | X ω < Y ω} = 0 := by
      change ∀ᵐ ω ∂P, Y ω ≤ X ω at hord
      rw [ae_iff] at hord
      simpa only [not_le] using hord
    simp [heq]
  simpa using coupled_mean_bound hY hX hlY hlX hb hpr

theorem coupled_mono (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P) (hord : Y ≤ᵐ[P] X)
    (x : Plane) : planeTime π x ≤ planeTime ν x := by
  refine le_of_tendsto_of_tendsto' (tendsto_envelope_approximation π x)
    (tendsto_envelope_approximation ν x) ?_
  intro k
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_of_tendsto_of_tendsto' (tendsto_meanTime_div _ _) (tendsto_meanTime_div _ _) ?_
  exact fun m ↦ div_le_div_of_nonneg_right (coupled_mean_mono hX hY hlX hlY hord _)
    (Nat.cast_nonneg m)

/-- (2.7) for any coupling as in Lemma 2.1. -/
theorem coupled_bracket (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y π.val P) (hn : 0 < n)
    (hord : Y ≤ᵐ[P] X)
    (hpr : P {ω | Y ω + 1 / (n : ℝ≥0) < X ω} ≤ ↑((2 : ℝ≥0) / (n : ℝ≥0) ^ 2))
    (x : Direction) :
    planeTime π x.val ≤ planeTime ν x.val ∧ planeTime ν x.val ≤ upper π x n :=
  ⟨coupled_mono hX hY hlX hlY hord _, coupled_le_upper hX hY hlX hlY hn hpr _⟩

end ProofAtlas.FPP.Lattice

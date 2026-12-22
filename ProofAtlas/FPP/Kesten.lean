module

public import ProofAtlas.FPP.Animal
public import ProofAtlas.FPP.Sharpness

/-!
# Length control for the stability lemma in §6

A uniform integrable bound for the excess of a simple path's length
over a constant times its cost. This gives the length estimate needed
for a selected minimum path, without resolving ties measurably here.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Filter Set Explore
open scoped NNReal ENNReal

namespace Animal

def bin (a t : ℝ≥0) : ℝ≥0 := if t < a then 0 else 1

theorem measurable_bin (a : ℝ≥0) : Measurable (bin a) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem bin_mass (ν : ProbabilityMeasure ℝ≥0) (a : ℝ≥0) :
    ν.map (bin a) {0} = ν (Iio a) := by
  rw [ProbabilityMeasure.map_apply ν (measurable_bin a).aemeasurable (measurableSet_singleton _)]
  congr 1
  ext x
  by_cases hx : x < a <;> simp [bin,hx]

theorem bin_field (ν : ProbabilityMeasure ℝ≥0) (a : ℝ≥0) :
    MeasurePreserving (fun w : Environment => bin a ∘ w) (field ν) (field (ν.map (bin a))) :=
  ⟨measurable_pi_iff.mpr fun i => (measurable_bin a).comp (measurable_pi_apply i),
    (field_law (measurable_bin a) (ρ := ν.map (bin a)) (P := ν.toMeasure)
      ⟨(measurable_bin a).aemeasurable,rfl⟩).map_eq⟩

theorem count_bound (a : ℝ≥0) (w : Environment) (l : List Bond) :
    (closedCount (bin a ∘ w) l : ℝ) * a ≤ ((l.map w).sum : ℝ) := by
  induction l with
  | nil => simp [closedCount]
  | cons e l ih =>
    by_cases h : w e < a
    · simp [closedCount, bin, h] at ih ⊢
      exact ih.trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
    have hle := NNReal.coe_le_coe.mpr (not_lt.mp h)
    simp [closedCount, bin, not_lt.mp h] at ih ⊢
    linarith

theorem crossing_zero {ℓ : ℕ} (hℓ : 0 < ℓ) :
    crossing 4 ℓ 0 0 ⊆ longLinks ℓ := by
  intro w hw
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hw
  obtain ⟨y,⟨_,hxy⟩,l,hl,hc⟩ := mem_iUnion₂.mp h
  have hopen : ∀ e ∈ l, w e = 0 := by
    intro e he
    have hle := NNReal.coe_le_coe.mpr (List.le_sum_of_mem (List.mem_map_of_mem (f := w) he))
    apply NNReal.coe_eq_zero.mp
    exact le_antisymm (hle.trans (by simpa using hc)) (NNReal.coe_nonneg _)
  exact mem_iUnion₂.mpr ⟨x,originCell_mem hx,y-x,by omega,link_shift ⟨l,hl,hopen⟩⟩

/-- A single mesh works for all laws below a prescribed subcritical zero mass. -/
theorem uniform_window {ρ : ℝ≥0} (hρ : ρ < bondThreshold) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ ν : ProbabilityMeasure ℝ≥0, ν {0} ≤ ρ →
      ∀ k : ℕ, field ν (rareCells ℓ k) ≤ ((2:ℝ≥0∞)⁻¹)^k := by
  let μ := bernoulli ρ
  have he : μ {0} = ρ := bernoulli_zero (hρ.le.trans bondThreshold_le_one)
  obtain ⟨r,L,hr,hlt,hL,h⟩ := subcritical_decay (ν:=μ) (he.trans_lt hρ)
  let β := ((4 * Fintype.card (Colors 4) : ℝ≥0∞)⁻¹)^484
  have hβ : β ≠ ∞ := by unfold β; rw [card_colors]; finiteness
  have hp : 0 < β.toReal := ENNReal.toReal_pos
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))) hβ
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hlt).const_mul ((L:ℝ)^2)
  rw [mul_zero] at ht
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop 0)).exists
  let ℓ := L*n
  have hℓ : 0 < ℓ := Nat.mul_pos hL hn'
  refine ⟨ℓ,hℓ,fun ν hν k => ?_⟩
  have hrare : field ν (crossing 4 ℓ 0 0) ≤ β := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hβ]
    refine (measureReal_mono (crossing_zero hℓ) (measure_ne_top _ _)).trans
      ((longLinks_le ν ℓ).trans ?_)
    have hh := (escape_increasing ℓ).le_of_zero_le (escape_measurable ℓ)
      (hν.trans_eq he.symm)
    refine (mul_le_mul_of_nonneg_left (hh.trans (h n)) (sq_nonneg _)).trans ?_
    unfold ℓ
    rw [Nat.cast_mul, mul_pow, mul_assoc]
    exact hn.le
  exact paths_bound (badCell_indep ν 4 hℓ 0 0)
    (fun i => (badCell_measure ν 4 ℓ 0 0 i).trans_le hrare)
    _ (starts_count 4 k 0) (starts_size 4 k 0)

def excessSeries : ℝ := ∑' k : ℕ, (k:ℝ) * ((2:ℝ)⁻¹)^k

theorem excessSeries_nonneg : 0 ≤ excessSeries := tsum_nonneg fun _ => by positivity

theorem envelope (ν : ProbabilityMeasure ℝ≥0) {ℓ : ℕ}
    (h : ∀ k : ℕ, field ν (rareCells ℓ k) ≤ ((2:ℝ≥0∞)⁻¹)^k) :
    ∃ F : Environment → ℝ, Integrable F (field ν) ∧ (∫ w, F w ∂field ν) ≤ excessSeries ∧
      (∀ w, 0 ≤ F w) ∧ ∀ᵐ w ∂field ν, ∀ k, w ∈ rareCells ℓ k → (k:ℝ) ≤ F w := by
  let E := fun k => toMeasurable (field ν) (rareCells ℓ k)
  let f := fun k : ℕ => (E k).indicator (fun _ => (k:ℝ≥0∞))
  let F := fun w => ∑' k, f k w
  have hm (k) : Measurable (f k) := measurable_const.indicator (measurableSet_toMeasurable ..)
  have hF : Measurable F := Measurable.tsum hm
  have hsum : Summable (fun k : ℕ => (k:ℝ) * ((2:ℝ)⁻¹)^k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(2:ℝ)⁻¹‖ < 1 by norm_num)
  have hle : (∫⁻ w, F w ∂field ν) ≤ ENNReal.ofReal excessSeries := by
    unfold F excessSeries
    rw [lintegral_tsum (fun i => (hm i).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    apply ENNReal.tsum_le_tsum
    intro k
    unfold f E
    rw [lintegral_indicator_const (measurableSet_toMeasurable ..), measure_toMeasurable,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (h k) _
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae := ae_lt_top hF hne
  refine ⟨fun w => (F w).toReal, integrable_toReal_of_lintegral_ne_top hF.aemeasurable hne,
    ?_, fun _ => ENNReal.toReal_nonneg, ?_⟩
  · rw [integral_toReal hF.aemeasurable hae]
    exact ENNReal.toReal_le_of_le_ofReal excessSeries_nonneg hle
  filter_upwards [hae] with w hw k hk
  have hx : (k:ℝ≥0∞) ≤ F w := by
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => f i w) k)
    unfold f E
    rw [indicator_of_mem (subset_toMeasurable _ _ hk)]
  simpa using ENNReal.toReal_mono hw.ne hx

end Animal

open Animal

/-- The length estimate needed in Lemma 6.1. The random remainder is
integrable uniformly in the law. The same value works for every box
and every simple path on a given environment. -/
theorem kesten {ρ a : ℝ≥0} (hρ : ρ < bondThreshold) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ProbabilityMeasure ℝ≥0, ν (Set.Iio a) ≤ ρ →
    ∃ R : Environment → ℝ, Integrable R (field ν) ∧ (∫ w, R w ∂field ν) ≤ C ∧
      (∀ w, 0 ≤ R w) ∧ ∀ᵐ w : Environment ∂field ν, ∀ (V : Finset Vertex) (z : Vertex) (l : List Bond),
        l ∈ paths V 0 z → (l.length : ℝ) ≤ C * ((l.map w).sum : ℝ) + R w := by
  obtain ⟨ℓ,hℓ,h⟩ := uniform_window hρ
  let B := 242 * (ℓ:ℝ)^2
  let C := max (B / a) (B + (ℓ:ℝ)^2 * excessSeries)
  have hB : 0 < B := by unfold B; positivity
  have ha' := NNReal.coe_pos.mpr ha
  have hC : 0 < C := (div_pos hB ha').trans_le (le_max_left _ _)
  refine ⟨C,hC,fun ν hν => ?_⟩
  let μ := ν.map (bin a)
  let Z := fun w : Environment => bin a ∘ w
  have hm : MeasurePreserving Z (field ν) (field μ) := bin_field _ _
  obtain ⟨F,hF,hi,hp,he⟩ := Animal.envelope μ (h μ ((bin_mass ν a).trans_le hν))
  let G := F ∘ Z
  have hG : Integrable G (field ν) := hm.hasLaw.integrable_comp hF
  have hg : (∫ w, G w ∂field ν) ≤ excessSeries :=
    (hm.hasLaw.integral_comp hF.aestronglyMeasurable).trans_le hi
  refine ⟨fun w => B + (ℓ:ℝ)^2 * G w, (integrable_const B).add (hG.const_mul _), ?_, ?_, ?_⟩
  · rw [integral_add (integrable_const _) (hG.const_mul _), integral_const,
      integral_const_mul, probReal_univ, one_smul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (sq_nonneg _))).trans (le_max_right _ _)
  · exact fun _ => add_nonneg hB.le (mul_nonneg (sq_nonneg _) (hp _))
  filter_upwards [hm.quasiMeasurePreserving.ae he] with w hw V z l hl
  rcases length_or_rare hℓ (Z w) hl with hlen | ⟨k,hk,hlen⟩
  · have hc : (closedCount (Z w) l:ℝ) ≤ ((l.map w).sum:ℝ) / a :=
      (le_div_iff₀ ha').mpr (count_bound _ _ _)
    have hx : (l.length : ℝ) ≤ B * (closedCount (Z w) l:ℝ) + B := by
      unfold B
      have hlen' := Nat.cast_le (α := ℝ) |>.mpr hlen
      push_cast at hlen'
      linarith
    refine hx.trans (add_le_add ?_ (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (hp _))))
    refine (mul_le_mul_of_nonneg_left hc hB.le).trans ?_
    rw [← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (NNReal.coe_nonneg _)
  · have hlen' := Nat.cast_le (α := ℝ) |>.mpr hlen
    push_cast at hlen'
    rw [mul_comm] at hlen'
    exact (hlen'.trans (mul_le_mul_of_nonneg_left (hw k hk) (sq_nonneg _))).trans
      ((le_add_of_nonneg_left hB.le).trans (le_add_of_nonneg_left
        (mul_nonneg hC.le (NNReal.coe_nonneg _))))

end ProofAtlas.FPP.Lattice

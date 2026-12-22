module

public import ProofAtlas.FPP.Exponential

/-!
# Positivity of the time constant from a finite set

Choose a window whose zero-cost escape event is sufficiently rare.
Hold that window fixed and make the allowed crossing cost small.
The exceptional event that some edge is cheap but strictly positive
can then be made arbitrarily rare, including for laws with atoms.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Explore

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

def originCell (ℓ : ℕ) : Finset Vertex :=
  Finset.Ico (0:ℤ) ℓ ×ˢ Finset.Ico (0:ℤ) ℓ

theorem originCell_card (ℓ : ℕ) : (originCell ℓ).card = ℓ^2 := by
  simp [originCell, Int.card_Ico, sq]

theorem originCell_mem {ℓ : ℕ} {x : Vertex} (hx : x ∈ enlarged 0 ℓ 0) : x ∈ originCell ℓ := by
  simpa [originCell, enlarged, window] using hx

def longLinks (ℓ : ℕ) : Set Environment :=
  ⋃ x ∈ originCell ℓ, shift x ⁻¹' escape ℓ

theorem longLinks_le (ν : ProbabilityMeasure ℝ≥0) (ℓ : ℕ) :
    (field ν).real (longLinks ℓ) ≤ (ℓ:ℝ)^2 * (field ν).real (escape ℓ) := by
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  have he (x : Vertex) := (shift_measurePreserving ν x).measureReal_preimage
    (escape_measurable ℓ).nullMeasurableSet
  simp only [he, Finset.sum_const, nsmul_eq_mul, originCell_card, Nat.cast_pow]

theorem longLinks_small (ν : ProbabilityMeasure ℝ≥0) {K : Finset Vertex}
    (hK : (0:Vertex) ∈ K) (hf : flux ν K < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (field ν).real (longLinks ℓ) < ε := by
  obtain ⟨L,hL,h⟩ := escape_decay ν hK hf
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (flux_nonneg ν K) hf).const_mul
    ((L:ℝ)^2)
  rw [mul_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨L*k, Nat.mul_pos hL hk', (longLinks_le _ _).trans_lt ?_⟩
  rw [Nat.cast_mul, mul_pow, mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h k) (sq_nonneg _)) (sq_nonneg _)) hk

def tiny (E : Set Bond) (m : ℕ) : Set Environment :=
  ⋃ e ∈ E, {w : Environment | 0 < (w e : ℝ) ∧ (w e : ℝ) ≤ 1 / (m+1:ℝ)}

theorem tiny_tendsto (ν : ProbabilityMeasure ℝ≥0) {E : Set Bond} (hE : E.Finite) :
    Tendsto (fun m => (field ν).real (tiny E m)) atTop (𝓝 0) := by
  have hm (m) : MeasurableSet (tiny E m) := by
    exact hE.measurableSet_biUnion fun e _ =>
      measurableSet_Ioc.preimage (measurable_pi_apply e).coe_nnreal_real
  have ha : Antitone (tiny E) := by
    intro m n h w hw
    obtain ⟨e,he,hp,hq⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨e,he,hp,hq.trans (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))⟩
  have he : (⋂ n, tiny E n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hn : ∀ᶠ n : ℕ in atTop, ∀ e ∈ E, 0 < (w e:ℝ) → 1 / (n+1:ℝ) < (w e:ℝ) := by
      apply hE.eventually_all.mpr
      intro e _
      by_cases hp : 0 < (w e:ℝ)
      · obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
        filter_upwards [eventually_ge_atTop k] with n hn _
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hk
      exact Eventually.of_forall fun _ h => (hp h).elim
    obtain ⟨n,h⟩ := hn.exists
    obtain ⟨e,he',hp,hq⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hw n)
    exact (h _ he' hp).not_ge hq
  have ht := tendsto_measure_iInter_atTop (μ := field ν) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

def axis (δ : ℝ) : Plane →ₗ[ℝ] ℝ := δ • LinearMap.fst ℝ ℝ ℝ

theorem axis_bound {δ : ℝ} (hδ : 0 < δ) (x : Plane) : axis δ x ≤ δ * ‖x‖ := by
  change δ * x.1 ≤ _
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_left _ _)) hδ.le

theorem axis_threshold {δ : ℝ} (hδ : 0 < δ) : threshold 4 δ δ = threshold 4 1 1 := by
  have he : 2 * (δ + δ) * ↑(Fintype.card (Colors 4)) / δ =
      2 * ((1:ℝ)+1) * ↑(Fintype.card (Colors 4)) / 1 := by field_simp
  rw [threshold, threshold, exponent, exponent, he]

theorem axis_subset {ℓ m : ℕ} (hℓ : 0 < ℓ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ * (↑(4*ℓ:ℕ):ℝ) ≤ 1 / (m+1:ℝ)) :
    crossing 4 ℓ (axis δ) δ ⊆ longLinks ℓ ∪ tiny (bondsIn (enlarged 4 ℓ 0)) m := by
  intro w hw
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨y,⟨_,hxy⟩,l,hl,hc⟩ := Set.mem_iUnion₂.mp h
  have hbound : ((l.map w).sum : ℝ) ≤ 1 / (m+1:ℝ) := by
    have hh := axis_bound hδ (point (y-x))
    rw [point_norm, hxy] at hh
    linarith
  apply or_iff_not_imp_right.mpr
  intro hnot
  have hopen : ∀ e ∈ l, w e = 0 := by
    intro e he
    by_contra hne
    have hp := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := w) he)
    exact hnot (Set.mem_iUnion₂.mpr ⟨e,hl.edges _ he,hp,
      (NNReal.coe_le_coe.mpr hle).trans hbound⟩)
  exact Set.mem_iUnion₂.mpr ⟨x,originCell_mem hx, y-x, by omega, link_shift ⟨l,hl,hopen⟩⟩

theorem positive_of_small_flux (ν : normalizedLaws) {K : Finset Vertex}
    (hK : (0:Vertex) ∈ K) (hf : flux ν.val K < 1) :
    0 < timeConstant ν east := by
  have ht : threshold 4 1 1 ≠ ∞ := by rw [threshold,card_colors]; finiteness
  have hp : 0 < (threshold 4 1 1).toReal :=
    ENNReal.toReal_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))) ht
  obtain ⟨ℓ,hℓ,hl⟩ := longLinks_small ν.val hK hf (half_pos hp)
  obtain ⟨m,hm⟩ := ((tiny_tendsto ν.val (bondsIn_finite (enlarged_finite 4 ℓ 0))).eventually
    (gt_mem_nhds (half_pos hp))).exists
  let δ := (1 / (m+1:ℝ)) / (2 * (↑(4*ℓ:ℕ):ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 2 * δ * (↑(4*ℓ:ℕ):ℝ) ≤ 1 / (m+1:ℝ) := by
    unfold δ
    rw [mul_comm 2, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hrare : field ν.val (crossing 4 ℓ (axis δ) δ) ≤ threshold 4 δ δ := by
    rw [axis_threshold hδ, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) ht]
    refine (measureReal_mono (axis_subset hℓ hδ hsmall) (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    exact (add_lt_add hl hm).le.trans_eq (add_halves _)
  have h := lower_certificate ν (H:=4) (by decide) hℓ hδ.le (axis_bound hδ) hδ
    (by norm_num; linarith) hrare (point east)
  rw [planeTime_point] at h
  exact lt_of_lt_of_le (by simpa [point,east,axis] using hδ) h

end ProofAtlas.FPP.Lattice.Explore

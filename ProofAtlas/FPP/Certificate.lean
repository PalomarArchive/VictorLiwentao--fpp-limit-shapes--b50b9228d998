module

public import ProofAtlas.FPP.Marks

/-!
# Lower certificate, Lemma 3.1

We pass to expectations by Fatou's lemma along each fixed ray. In this
direction the proof therefore does not need almost sure convergence of
passage times or the shape theorem.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- The integer ceiling `⌈D/θ⌉` of (3.1). -/
noncomputable def exponent (H : ℕ) (a δ : ℝ) : ℕ :=
  ⌈2 * (a + δ) * Fintype.card (Colors H) / δ⌉₊

/-- Threshold `β` of (3.1). -/
noncomputable def threshold (H : ℕ) (a δ : ℝ) : ℝ≥0∞ :=
  ((4 * Fintype.card (Colors H) : ℝ≥0∞)⁻¹) ^ exponent H a δ

private theorem few_from_count {H m k : ℕ} {a δ : ℝ} (hδ : 0 < δ)
    (h : exponent H a δ * m < Fintype.card (Colors H) * k) :
    2 * (a + δ) * m ≤ δ * k := by
  let D := Fintype.card (Colors H)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : 2 * (a + δ) * D ≤ (exponent H a δ : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have h' : (exponent H a δ : ℝ) * m < (D : ℝ) * k := by exact_mod_cast h
  apply (mul_le_mul_iff_left₀ hD).mp
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right h'.le hδ.le]

private theorem card_bad {C Ω : Type*} [DecidableEq C] {c : ℕ → C} {l : List ℕ}
    (b : C → Set Ω) (w : Ω) (hn : (l.map c).Nodup)
    (flag : C → Bool) (hf : ∀ i, flag i = true ↔ w ∈ b i) :
    (badStarts b (l.map c).toFinset w).card = (l.filter (flag ∘ c)).length := by
  classical
  have he : badStarts b (l.map c).toFinset w = ((l.map c).filter flag).toFinset := by
    rw [List.toFinset_filter]
    exact Finset.filter_congr fun i _ => (hf i).symm
  rw [he, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map]

variable {H ℓ b : ℕ} {a δ : ℝ} {q : Plane →ₗ[ℝ] ℝ} {w : Bond → ℝ≥0}
variable {t : ℝ≥0} {z : Vertex}

/-- Once all sufficiently large starting sets have few bad cells, the
lower bound holds simultaneously for every sufficiently distant trip. -/
theorem Trip.certificate (trip : Trip b w 0 z t) (hH : 0 < H) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖) (hδ : 0 < δ)
    (sep : 4*a ≤ δ * H) {K : ℕ}
    (few : ∀ k ≥ K, ∀ s ∈ starts H k 0,
      exponent H a δ * (badStarts (badCell H ℓ q δ) s w).card < Fintype.card (Colors H) * k)
    (far : ((K : ℝ)+1) * (ℓ + (↑(H*ℓ : ℕ) : ℝ)) < ‖point z‖) :
    q (point z) - a * (ℓ + (↑(H*ℓ : ℕ) : ℝ)) ≤ t := by
  classical
  obtain ⟨J, p, c, r, h0, hm, hend, _, rfl⟩ := trip.marked hH hℓ
  let labels := fun j => cell ℓ (p j)
  let x := fun j => point (p j)
  have hx0 : x 0 = 0 := by simp [x, h0, point]
  obtain ⟨l, h⟩ := LastVisits.exists_list labels (Nat.zero_le J)
  have hcell (i j) (he : labels i = labels j) : ‖x i - x j‖ ≤ (ℓ : ℝ) := by
    rw [show x i - x j = point (p i - p j) from (point_sub _ _).symm, point_norm]
    exact_mod_cast cell_small hℓ he
  have hrest : ‖point z - x J‖ ≤ (↑(H*ℓ : ℕ) : ℝ) := by
    rw [show x J = point (p J) from rfl, ← point_sub, point_norm]
    exact_mod_cast hend.le
  have hstep (i) (hi : i < J) : ‖x (i+1) - x i‖ ≤ (↑(H*ℓ : ℕ) : ℝ) := by
    simp only [x, ← point_sub, point_norm, (hm i hi).1, le_refl]
  have hlarge : K ≤ l.length := by
    have hb := h.extent hcell hrest hstep
    rw [hx0, sub_zero] at hb
    by_contra! hn
    have hn' : (l.length : ℝ) < K := by exact_mod_cast hn
    exact far.not_ge (hb.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left hn'.le 1) (by positivity)))
  have hstart : (l.map labels).toFinset ∈ starts H l.length 0 := by
    have hzero : labels 0 = 0 := by simp [labels, h0, cell]
    rw [← hzero]
    exact retained_mem_starts h (fun i hi => cell_step hℓ (hm i hi).1.le)
  let flag (i : Vertex) : Bool := decide (w ∈ badCell H ℓ q δ i)
  have hflag (i) : flag i = true ↔ w ∈ badCell H ℓ q δ i := by simp [flag]
  have hcount := few l.length hlarge _ hstart
  have hn := h.distinct
  rw [List.map_append] at hn
  rw [card_bad _ _ hn.of_append_left flag hflag] at hcount
  have hcost (i) (hi : i < J) (hgood : flag (labels i) = false) :
      q (x (i+1) - x i) + δ * (↑(H*ℓ : ℕ) : ℝ) ≤ c i := by
    apply (hm i hi).2.threshold hℓ (hm i hi).1 q δ
    intro hw
    exact (Bool.false_ne_true (hgood.symm.trans ((hflag _).mpr hw)))
  have hsep : 4*a*ℓ ≤ δ * (↑(H*ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right sep (Nat.cast_nonneg _)
  have hres := h.lower_bound q ha hq hcell hrest hstep
    (t := fun i => (c i : ℝ)) (fun _ _ => NNReal.coe_nonneg _) flag hcost hsep
    (few_from_count hδ hcount)
  rw [hx0, sub_zero] at hres
  rw [NNReal.coe_add, NNReal.coe_sum]
  exact hres.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))

theorem ae_passage_lower (ν : ProbabilityMeasure ℝ≥0) (hH : 0 < H) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖) (hδ : 0 < δ) (sep : 4*a ≤ δ * H)
    (rare : field ν (crossing H ℓ q δ) ≤ threshold H a δ) :
    ∀ᵐ w ∂field ν, ∃ M : ℝ, ∀ z : Vertex, M < ‖point z‖ →
      q (point z) - a * (ℓ + (↑(H*ℓ : ℕ) : ℝ)) ≤ passageTime z w := by
  filter_upwards [ae_few_bad_cells ν H hℓ q δ (exponent H a δ) rare] with w hw
  obtain ⟨K, hK⟩ := eventually_atTop.mp hw
  refine ⟨((K : ℝ)+1) * (ℓ + (↑(H*ℓ : ℕ) : ℝ)), fun z hz => ?_⟩
  rw [← Real.toNNReal_le_iff_le_coe]
  apply le_csInf (costSet_nonempty z w)
  rintro t ⟨b, trip⟩
  exact Real.toNNReal_le_iff_le_coe.mpr (trip.certificate hH hℓ ha hq hδ sep hK hz)


/-- Passing from a uniform additive error almost surely to a deterministic
bound on the expected time constant. Fatou is applied only to nonnegative
variables, including when the support functional is negative on the ray. -/
theorem lower_of_ae_passage (ν : normalizedLaws) (q : Plane →ₗ[ℝ] ℝ) (C : ℝ)
    (h : ∀ᵐ w ∂field ν.val, ∃ M : ℝ, ∀ z : Vertex, M < ‖point z‖ →
      q (point z) - C ≤ passageTime z w) (z : Vertex) :
    q (point z) ≤ timeConstant ν z := by
  by_cases hz : point z = 0
  · rw [hz, map_zero]
    exact timeConstant_nonneg _ _
  let X (n : ℕ) (w : Bond → ℝ≥0) :=
    (n : ℝ≥0∞)⁻¹ * ↑(passageTime (n • z) w)
  have hm (n : ℕ) : Measurable (fun w => (passageTime (n • z) w : ℝ≥0∞)) :=
    (passageTime_upperSemicontinuous _).measurable.coe_nnreal_ennreal
  have hmX (n) : Measurable (X n) := measurable_const.mul (hm n)
  have hE : Tendsto (fun n => ∫⁻ w, X n w ∂field ν.val)
      atTop (𝓝 (ENNReal.ofReal (timeConstant ν z))) := by
    apply (ENNReal.tendsto_ofReal (tendsto_meanTime_div ν z)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), meanTime,
      ENNReal.ofReal_toReal (expected_ne_top _ _), ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul]
    exact (lintegral_const_mul _ (hm n)).symm
  have hN : Tendsto (fun n : ℕ => ‖point (n • z)‖) atTop atTop := by
    simp only [point_nsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hz)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (q (point z) - C / n))
      atTop (𝓝 (ENNReal.ofReal (q (point z)))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [sub_zero] using (tendsto_const_nhds (x := q (point z))).sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  have hl : ∀ᵐ w ∂field ν.val,
      ENNReal.ofReal (q (point z)) ≤ liminf (fun n => X n w) atTop := by
    filter_upwards [h] with w hw
    obtain ⟨M, hM⟩ := hw
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop 0, hN.eventually (eventually_gt_atTop M)] with n hn hmn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdir := hM (n • z) hmn
    rw [point_nsmul, map_smul, smul_eq_mul] at hdir
    have hdiv : q (point z) - C / n ≤ (passageTime (n • z) w : ℝ) / n := by
      rw [sub_div' hn'.ne', div_le_div_iff_of_pos_right hn']
      simpa only [mul_comm] using hdir
    apply (ENNReal.ofReal_mono hdiv).trans
    rw [ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul]
  have hf := (lintegral_mono_ae hl).trans
    (lintegral_liminf_le (f := X) (u := atTop) hmX)
  rw [lintegral_const, measure_univ, mul_one, hE.liminf_eq] at hf
  exact (ENNReal.ofReal_le_ofReal_iff (timeConstant_nonneg _ _)).mp hf

/-- Lemma 3.1 for every normalized Borel law, including critical laws.
It is enough that the bad-event probability be *at most* the threshold. -/
theorem lower_certificate (ν : normalizedLaws) (hH : 0 < H) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖) (hδ : 0 < δ) (sep : 4*a ≤ δ * H)
    (rare : field ν.val (crossing H ℓ q δ) ≤ threshold H a δ) (v : Plane) :
    q v ≤ planeTime ν v := by
  have hint := lower_of_ae_passage ν q _ (ae_passage_lower ν.val hH hℓ ha hq hδ sep rare)
  have hs (s : Sample) : q (location s) ≤ planeTime ν (location s) := by
    rw [planeTime_location, location, map_smul, smul_eq_mul, sampleTime, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hint _) (by positivity)
  exact le_of_tendsto_of_tendsto'
    ((q.continuous_of_finiteDimensional.tendsto v).comp (tendsto_location v))
    (((planeTime_continuous ν).tendsto v).comp (tendsto_location v))
    (fun n => hs (approximation v n))

end ProofAtlas.FPP.Lattice

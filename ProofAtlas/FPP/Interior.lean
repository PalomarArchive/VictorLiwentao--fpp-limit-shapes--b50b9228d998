module

public import ProofAtlas.FPP.GridCover
public import ProofAtlas.FPP.RayLimit

/-!
# Interior certificates, Lemma 3.2

We prove existence at fixed aspect ratio directly using convergence in
probability on finitely many lattice rays. The proof subdivides tile edges
before letting the cell side tend to infinity along multiples of the chosen
subdivision. This suffices to find a passing finite graph.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {H M n : ℕ} {q : Plane →ₗ[ℝ] ℝ} {a δ : ℝ}

private theorem strip_bound (ν : normalizedLaws) (H M : ℕ) {ε : ℝ} (hε : 0 < ε)
    {B : ℝ} (hb : ((strips H M).card : ℝ) * (1458 / ε)^2 < B) :
    ∀ᶠ n in atTop, (field ν.val).real (⋃ p ∈ strips H M, stripFailure ν ε n p) < B := by
  let A (p : Vertex × Vertex) (n : ℕ) :=
    {w | ε ≤ |(passageTime (n • p.1) w : ℝ) / n - timeConstant ν p.1|}
  have hA (p : Vertex × Vertex) :
      Tendsto (fun n => (field ν.val).real (A p n)) atTop (𝓝 0) := by
    simpa only [A, travel, Real.dist_eq] using
      (tendstoInMeasure_iff_measureReal_dist.mp (tendsto_travel_probability ν p.1) ε hε)
  have hsum := tendsto_finsetSum (strips H M)
    (fun p _ => (hA p).add (tendsto_const_nhds (x := (1458 / ε)^2)))
  simp only [zero_add, Finset.sum_const, nsmul_eq_mul] at hsum
  filter_upwards [hsum.eventually_lt_const hb, eventually_gt_atTop 0] with n h hn
  apply lt_of_le_of_lt (measureReal_biUnion_finset_le _ _) _
  apply lt_of_le_of_lt _ h
  apply Finset.sum_le_sum
  intro p hp
  apply (measureReal_union_le _ _).trans
  exact add_le_add (measureReal_mono (fun w hw => show ε ≤ |(passageTime (n • p.1) w : ℝ) / n - timeConstant ν p.1| from le_of_lt hw) (measure_ne_top _ _))
    (stripCost_tail ν hn _ (strips_unit hp) hε)

/-- Choose a fine subdivision. The count grows linearly in M and the
Markov estimate on a segment falls quadratically. -/
private theorem fine_subdivision (hH : 0 < H) (hδ : 0 < δ) {B : ℝ} (hB : 0 < B) :
    ∃ M : ℕ, 0 < M ∧ 1458 ≤ δ*H*M/3 ∧
      ((strips H M).card : ℝ) * (1458 / (δ*H*M/3))^2 < B := by
  have hD : 0 < δ * H := mul_pos hδ (Nat.cast_pos.mpr hH)
  let C := 8*((H : ℝ)+1)^2 * (3*1458/(δ*H))^2
  have hlim : Tendsto (fun M : ℕ => C / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlarge : Tendsto (fun M : ℕ => δ*H*M) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hD
  obtain ⟨M, ⟨hb, hm⟩, hM⟩ := (((hlim.eventually_lt_const hB).and
    (hlarge.eventually (eventually_ge_atTop (1458*3)))).and (eventually_gt_atTop 0)).exists
  refine ⟨M, hM, (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr hm, ?_⟩
  have hcount : ((strips H M).card : ℝ) ≤ 8*((H : ℝ)+1)^2*M := by
    exact_mod_cast strips_count H M
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) _
  convert hb using 1
  unfold C
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  field_simp

/-- With the aspect ratio fixed, a cell size attains any prescribed
strict positive upper bound on the bad probability. -/
theorem exists_small_crossing (ν : normalizedLaws) (ha : 0 ≤ a)
    (hq : ∀ u, q u ≤ a * ‖u‖) (hδ : 0 < δ) (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u)
    (hH : 2 < H) (margin : 8*δ + 2*a + 1458 < δ*(H : ℝ))
    {B : ℝ≥0∞} (hB : 0 < B) (hB' : B ≠ ∞) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ field ν.val (crossing H ℓ q δ) < B := by
  obtain ⟨M, hM, he, hcount⟩ := fine_subdivision (H := H) (by omega) hδ
    (ENNReal.toReal_pos hB.ne' hB')
  have he' : 0 < δ*H*M/3 := lt_of_lt_of_le (by norm_num) he
  obtain ⟨n, hb, hn⟩ := ((strip_bound ν H M he' hcount).and (eventually_gt_atTop 0)).exists
  refine ⟨M*n, Nat.mul_pos hM hn, ?_⟩
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) hB']
  exact (measureReal_mono (crossing_subset_strips ν ha hq hδ slack hH margin hM hn he) (measure_ne_top _ _)).trans_lt hb

/-- Lemma 3.2. One graph works on a whole weak neighborhood of the law.
The proof only uses the strict interior inequality and the original
four-sample moment normalization. -/
theorem interior_certificate (ν : normalizedLaws) (ha : 0 ≤ a)
    (hq : ∀ u, q u ≤ a * ‖u‖) (hδ : 0 < δ) (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u) :
    ∃ H ℓ : ℕ, 0 < H ∧ 0 < ℓ ∧ 4*a ≤ δ*H ∧
      ∀ᶠ ν' in 𝓝 ν.val, field ν' (crossing H ℓ q δ) < threshold H a δ := by
  obtain ⟨H, hh⟩ := exists_nat_gt (max 2 (max ((8*δ+2*a+1458)/δ) (4*a/δ)))
  have hH : 2 < H := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hh)
  have hD := lt_of_le_of_lt (le_max_right _ _) hh
  have hmargin := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_left _ _) hD)
  have hsep := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hD)
  rw [mul_comm (H : ℝ)] at hmargin hsep
  have hcard : 0 < (Fintype.card (Colors H) : ℝ≥0∞) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < threshold H a δ := ENNReal.pow_pos
    (ENNReal.inv_pos.mpr (by finiteness)) _
  have htop : threshold H a δ ≠ ∞ := ENNReal.pow_ne_top
    (ENNReal.inv_lt_top.mpr (by positivity)).ne
  obtain ⟨ℓ, hℓ, hsmall⟩ := exists_small_crossing ν ha hq hδ slack hH hmargin hpos htop
  exact ⟨H, ℓ, by omega, hℓ, hsep.le, crossing_persists hsmall⟩

end ProofAtlas.FPP.Lattice

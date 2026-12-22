module

public import ProofAtlas.FPP.RayLimit

/-!
# Almost sure upper bound along a ray

Work first on multiples of a fixed period. Put the bounded remainder at
the beginning of each path. Its cost then depends on only finitely many
fixed endpoints, even though the final endpoint is moving.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

variable {b k : ℕ} {z : Vertex} {a : ℝ}

theorem ae_block_lln (ν : normalizedLaws) (hz : 0 < radius z)
    (hb : radius z + 2 ≤ b) (r : ℕ) :
    ∀ᵐ w ∂field ν.val, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, block b z r i w) / n)
      atTop (𝓝 (finiteMean b z ν)) := by
  have h := strong_law_ae_real (block b z r)
    (boxCost_integrable ν _ hb)
    (fun _ _ hij => boxCost_indep ν hb (start_far hz b r hij))
    (fun _ => boxCost_identDistrib ν _ _ hb)
  simpa only [block, boxCost_integral ν _ hb] using h

theorem ae_period_bound (ν : normalizedLaws) (hz : 0 < radius z)
    (hk : 0 < k) (hb : radius (k • z) + 2 ≤ b) (ha : finiteMean b (k • z) ν < a*k) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ n : ℕ in atTop,
      travel ((n * (stride b * k)) • z) w ≤ a * (n * (stride b * k) : ℕ) := by
  have hz' : 0 < radius (k • z) := by rw [radius_nsmul]; exact Nat.mul_pos hk hz
  filter_upwards [ae_all_iff.mpr (ae_block_lln ν hz' hb)] with w hw
  have hu : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.range (stride b),
      (∑ i ∈ Finset.range n, block b (k • z) r i w) ≤ a*k*n := by
    apply (eventually_all_finset _).mpr
    intro r _
    filter_upwards [(hw r).eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with n hn hp
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn).le
  filter_upwards [hu] with n hn
  rw [← Nat.mul_assoc, mul_smul (n * stride b) k z]
  refine (travel_le_blocks hb n w).trans ((Finset.sum_le_sum hn).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem ae_some_period (ν : normalizedLaws) (hz : 0 < radius z) (ha : timeConstant ν z < a) :
    ∃ p : ℕ, 0 < p ∧ ∀ᵐ w ∂field ν.val, ∀ᶠ n : ℕ in atTop,
      travel ((n*p) • z) w ≤ a * (n*p : ℕ) := by
  obtain ⟨k, hk', hk⟩ := (((tendsto_meanTime_div ν z).eventually (gt_mem_nhds ha)).and
    (eventually_gt_atTop 0)).exists
  have hm := (div_lt_iff₀ (Nat.cast_pos.mpr hk)).mp hk'
  obtain ⟨m, hm'⟩ := ((tendsto_finiteMean ν (k • z)).eventually (gt_mem_nhds hm)).exists
  let b := radius (k • z) + 2 + m
  exact ⟨stride b * k, Nat.mul_pos (by simp [stride]) hk, ae_period_bound ν hz hk
    (Nat.le_add_right _ _) hm'⟩

/-- The upper bound in the almost sure directional limit. -/
theorem ae_ray_upper (ν : normalizedLaws) (z : Vertex) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ n : ℕ in atTop,
      travel (n • z) w ≤ (timeConstant ν z + ε) * n := by
  have hμ := timeConstant_nonneg ν z
  by_cases hz : 0 < radius z
  · let a := timeConstant ν z + ε/2
    have ha : timeConstant ν z < a := by unfold a; linarith
    obtain ⟨p, hp, he⟩ := ae_some_period ν hz ha
    have hall (r : ℕ) := (shift_measurePreserving ν.val (r • z)).quasiMeasurePreserving.ae he
    filter_upwards [ae_all_iff.mpr hall] with w hw
    have hdiv : Tendsto (fun n : ℕ => n/p) atTop atTop := by
      refine tendsto_atTop.mpr fun m => (eventually_ge_atTop (m*p)).mono ?_
      exact fun n hn => (Nat.le_div_iff_mul_le hp).mpr hn
    have ht : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.range p,
        travel (r • z) w ≤ ε/2 * n ∧
        travel ((n/p*p) • z) (shift (r • z) w) ≤ a * (n/p*p : ℕ) := by
      apply (eventually_all_finset _).mpr
      intro r _
      refine Eventually.and ?_ (hdiv.eventually (hw r))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (travel (r • z) w / (ε/2)))] with n hn
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hn
    filter_upwards [ht] with n hn
    obtain ⟨h1,h2⟩ := hn (n%p) (Finset.mem_range.mpr (Nat.mod_lt n hp))
    have hd : n • z = (n%p) • z + (n/p*p) • z := by
      rw [← add_smul, Nat.mul_comm (n/p), Nat.mod_add_div]
    have h3 := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self n p)) (hμ.trans ha.le)
    rw [hd]
    refine (travel_add _ _ _).trans ((add_le_add h1 (h2.trans h3)).trans_eq ?_)
    unfold a
    ring
  · have he : z = 0 := by simp [radius, Prod.ext_iff] at hz ⊢; omega
    exact ae_of_all _ fun w => Eventually.of_forall fun n => by
      rw [he, smul_zero, travel_zero, ← he]
      exact mul_nonneg (add_nonneg hμ hε.le) (Nat.cast_nonneg _)

end ProofAtlas.FPP.Lattice

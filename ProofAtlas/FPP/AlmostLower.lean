module

public import ProofAtlas.FPP.Uniform
public import ProofAtlas.FPP.RayBlocks

/-!
# The almost sure lower shape bound in every direction

Compactness in the uniform gap theorem selects a single finite table
for the desired tolerance. The retained supporting forms give simultaneous
lower bounds outside a random ball. The zero entry also covers laws with
vanishing time constant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section
namespace ProofAtlas.FPP.Lattice

theorem ae_kept_lower (ν : normalizedLaws) {n : ℕ} {q : ℚ × ℚ} (hq : q ∈ kept ν n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ R : ℕ in atTop, ∀ z : Vertex, R ≤ radius z →
      functional q (point z) - ε * (radius z : ℝ) ≤ travel z w := by
  obtain ⟨_, _, _, j, H, ℓ, hj, _, hH, hℓ, _, hsep, hrare⟩ := hq
  filter_upwards [ae_passage_lower ν.val hH hℓ (coeffNorm_nonneg q) (functional_le q)
    (by positivity : 0 < 1 / (j : ℝ)) hsep hrare.le] with w hw
  obtain ⟨M, hM⟩ := hw
  let B := coeffNorm q * (ℓ + (↑(H*ℓ : ℕ) : ℝ))
  obtain ⟨r, hr⟩ := exists_nat_gt (max M (B / ε))
  filter_upwards [eventually_ge_atTop r] with R hR z hz
  have h := hr.trans_le (Nat.cast_le.mpr (hR.trans hz))
  have hB := (div_lt_iff₀ hε).mp (max_lt_iff.mp h).2
  rw [mul_comm] at hB
  exact (sub_le_sub_left hB.le _).trans (hM z (by rw [point_norm]; exact (max_lt_iff.mp h).1))

/-- The lower half of the global almost sure shape theorem. -/
theorem ae_lower_all (ν : normalizedLaws) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ w ∂field ν.val, ∀ᶠ R : ℕ in atTop, ∀ z : Vertex, R ≤ radius z →
      planeTime ν (point z) - ε * (radius z : ℝ) ≤ travel z w := by
  obtain ⟨n, hn⟩ := (uniform_gap (half_pos hε)).exists
  let := (kept_finite ν n).fintype
  have hall := fun q : kept ν n => ae_kept_lower ν q.property _ (half_pos hε)
  filter_upwards [ae_all_iff.mpr hall] with w hw
  filter_upwards [eventually_all.mpr hw, eventually_gt_atTop 0] with R hR hr z hz
  have hp : 0 < (radius z : ℝ) := Nat.cast_pos.mpr (hr.trans_le hz)
  have hu : ‖ray z‖ = 1 := by
    rw [ray, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), point_norm,
      inv_mul_cancel₀ hp.ne']
  let x : Direction := ⟨ray z, hu⟩
  have hx : (radius z : ℝ) • x.val = point z := smul_inv_smul₀ hp.ne' _
  have ht : (radius z : ℝ) * planeTime ν x.val = planeTime ν (point z) := by
    rw [← hx, planeTime_smul, abs_of_pos hp]
  have hgap : planeTime ν x.val - lower ν x n < ε / 2 :=
    (sub_le_sub_right (planeTime_le_upper _ _ _) _).trans_lt (hn ν x)
  have hlin := mul_lt_mul_of_pos_left hgap hp
  rw [mul_sub, ht] at hlin
  rcases lower_attained ν x n with h | ⟨q, hq, h⟩
  · rw [h, mul_zero] at hlin
    linarith [travel_nonneg z w, mul_pos hε hp]
  · rw [← h, ← smul_eq_mul, ← map_smul, hx] at hlin
    linarith [hR ⟨q, hq⟩ z hz]

end ProofAtlas.FPP.Lattice

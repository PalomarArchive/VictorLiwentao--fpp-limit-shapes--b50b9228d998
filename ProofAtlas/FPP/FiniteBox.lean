module

public import ProofAtlas.FPP.Modulus

/-!
# A common finite window for expected passage times

Concatenate long translated boxes inside a larger box. The final endpoint
adjustment is made by coordinate steps moving toward the target, so even
when the adjustment is long the detours stay in the required window.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

variable {x y z : Vertex} {b B J : ℕ}

theorem finiteMean_le (ν : normalizedLaws) (hb : radius z + 2 ≤ b) :
    finiteMean b z ν ≤ 1458 * radius z := by
  have h : (1458 * ↑(radius z) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  rw [finiteMean_eq ν hb]
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono h (boxTime_lintegral_le ν hb)

private theorem boxTime_add (hx : radius x + 2 ≤ B) (hy : radius y + 2 ≤ b)
    (hxy : radius x + b ≤ B) (w : Environment) :
    boxTime B (x+y) w ≤ boxTime B x w + boxTime b y (shift x w) := by
  rw [← tsub_le_iff_right]
  apply le_csInf (trip_nonempty hx _)
  intro a ha
  rw [tsub_le_iff_right, ← tsub_le_iff_left]
  apply le_csInf (trip_nonempty hy _)
  intro c hc
  rw [tsub_le_iff_left]
  exact csInf_le ⟨0, fun _ _ => zero_le⟩ (Trip.append ha ((Trip.translate hc).enlarge hxy))

theorem finiteMean_add_le (ν : normalizedLaws) (hb : radius y + 2 ≤ b)
    (hxy : radius x + b ≤ B) (hs : radius (x+y) + 2 ≤ B) :
    finiteMean B (x+y) ν ≤ finiteMean B x ν + finiteMean b y ν := by
  have hx : radius x + 2 ≤ B := by omega
  have fin {u : Vertex} {m : ℕ} (hu : radius u + 2 ≤ m) :
      (∫⁻ w, ↑(boxTime m u w) ∂field ν.val) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp)) (boxTime_lintegral_le ν hu)
  rw [finiteMean_eq ν hs, finiteMean_eq ν hx, finiteMean_eq ν hb,
    ← ENNReal.toReal_add (fin hx) (fin hb)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin hx, fin hb⟩)
  rw [← (shift_measurePreserving ν.val x).lintegral_comp
    (boxTime_continuous hb).measurable.coe_nnreal_ennreal,
    ← lintegral_add_left (boxTime_continuous hx).measurable.coe_nnreal_ennreal]
  exact lintegral_mono fun w => by
    simpa only [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (boxTime_add hx hb hxy w)

/-- Move one step in each unfinished coordinate, always inside the square. -/
private theorem next_vertex (hx : radius x ≤ J) (hy : radius y ≤ J) {m : ℕ}
    (h : radius (y-x) ≤ m+1) :
    ∃ z, radius z ≤ J ∧ radius (z-x) ≤ 1 ∧ radius (y-z) ≤ m := by
  let step (i j : ℤ) := if i < j then i+1 else if i = j then i else i-1
  have hs (a b : ℤ) (ha : a.natAbs ≤ J) (hb : b.natAbs ≤ J)
      (hd : (b-a).natAbs ≤ m+1) :
      (step a b).natAbs ≤ J ∧ (step a b-a).natAbs ≤ 1 ∧ (b-step a b).natAbs ≤ m := by
    unfold step
    split_ifs <;> omega
  simp only [radius, max_le_iff, Prod.fst_sub, Prod.snd_sub] at hx hy h
  obtain ⟨a,b,c⟩ := hs x.1 y.1 hx.1 hy.1 h.1
  obtain ⟨d,e,f⟩ := hs x.2 y.2 hx.2 hy.2 h.2
  exact ⟨(step x.1 y.1,step x.2 y.2), max_le a d, max_le b e, max_le c f⟩

theorem finiteMean_join (ν : normalizedLaws) (hx : radius x ≤ J) (hy : radius y ≤ J)
    (hB : J+3 ≤ B) :
    finiteMean B y ν ≤ finiteMean B x ν + 1458 * radius (y-x) := by
  suffices ∀ m : ℕ, radius (y-x) ≤ m →
      finiteMean B y ν ≤ finiteMean B x ν + 1458 * m from this _ le_rfl
  intro m
  induction m generalizing x with
  | zero =>
    intro h
    have hxy : y=x := by
      simp only [radius, Prod.fst_sub, Prod.snd_sub] at h
      exact Prod.ext (by omega) (by omega)
    simp [hxy]
  | succ m ih =>
    intro h
    obtain ⟨z,hz,hs,hd⟩ := next_vertex hx hy h
    have hstep : finiteMean B z ν ≤ finiteMean B x ν + finiteMean 3 (z-x) ν := by
      have he : x + (z-x) = z := by abel
      simpa only [he] using finiteMean_add_le ν (x := x) (y := z-x) (B := B) (b := 3)
        (by omega) (by omega) (by rw [he]; omega)
    have hc := finiteMean_le ν (b := 3) (z := z-x) (by omega)
    have hcost : (radius (z-x) : ℝ) ≤ 1 := by exact_mod_cast hs
    push_cast
    linarith [ih hz hd]

theorem finiteMean_repeat (ν : normalizedLaws) (hb : radius z + 2 ≤ b)
    (m : ℕ) (hm : m * radius z + b ≤ B) :
    finiteMean B (m • z) ν ≤ m * finiteMean b z ν := by
  induction m with
  | zero =>
    simp only [zero_smul, Nat.cast_zero, zero_mul]
    have hz : radius 0 = 0 := by simp [radius]
    simpa [hz] using finiteMean_le ν (z := 0) (b := B) (by omega)
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    refine (finiteMean_add_le ν hb ?_ ?_).trans (add_le_add_left (ih (by omega)) _)
    · rw [radius_nsmul]
      omega
    · rw [← succ_nsmul, radius_nsmul, Nat.succ_mul]
      omega

theorem ray_norm (hz : 0 < radius z) : ‖ray z‖ = 1 := by
  have h : 0 < (radius z : ℝ) := Nat.cast_pos.mpr hz
  rw [ray, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), point_norm,
    inv_mul_cancel₀ h.ne']

private theorem recover_point (hz : 0 < radius z) : (radius z : ℝ) • ray z = point z := by
  rw [ray, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hz.ne'), one_smul]

theorem remainder_bound (hx : 0 < radius x) (hz : 0 < radius z) :
    (radius (x - (radius x / radius z) • z) : ℝ) ≤
      (radius x : ℝ) * dist (ray x) (ray z) + radius z := by
  let m := radius x / radius z
  have h₁ : (m : ℝ) * radius z ≤ radius x := by
    exact_mod_cast Nat.div_mul_le_self (radius x) (radius z)
  have h₂ : (radius x : ℝ) ≤ m * (radius z : ℝ) + radius z := by
    have h := Nat.mod_add_div (radius x) (radius z)
    have hh := Nat.mod_lt (radius x) hz
    rw [Nat.mul_comm] at h
    exact_mod_cast (show radius x ≤ m * radius z + radius z by unfold m; omega)
  rw [← point_dist, dist_eq_norm, point_nsmul]
  have he : point x - (m : ℝ) • point z =
      (radius x : ℝ) • (ray x - ray z) +
        ((radius x : ℝ) - m * (radius z : ℝ)) • ray z := by
    rw [smul_sub, sub_smul, ← smul_smul, recover_point hx, recover_point hz]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr h₁), ray_norm hz, mul_one, dist_eq_norm]
  linarith

theorem graph_to_window (ν : normalizedLaws) (hx : 0 < radius x) {n : ℕ}
    (hz : 0 < radius z) (hb : radius z + 2 ≤ b) (hbn : b ≤ n) :
    finiteMean (radius x + n + 2) x ν ≤
      radius x * graphBound ν (ray x) z b + 1458 * n := by
  let m := radius x / radius z
  have hm : m * radius z ≤ radius x := Nat.div_mul_le_self _ _
  have hm' : radius (m • z) ≤ radius x := by rw [radius_nsmul]; exact hm
  have hj := finiteMean_join ν (x := m • z) (y := x) (J := radius x)
    (B := radius x+n+2) hm' le_rfl (by omega)
  have hr := finiteMean_repeat ν hb m (B := radius x+n+2) (by omega)
  have hcost : (m : ℝ) * finiteMean b z ν ≤
      (radius x : ℝ) * (finiteMean b z ν / radius z) := by
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hz), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ENNReal.toReal_nonneg
  have hn : (radius z : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have hd := remainder_bound hx hz
  unfold graphBound
  unfold m at hj hr hcost
  linarith

/-- Corollary 4.2, the two bounds in (4.4), with n = k+1. -/
theorem window_error (ν : normalizedLaws) (hx : 0 < radius x) (k : ℕ) :
    0 ≤ (finiteMean (radius x + (k+1) + 2) x ν - timeConstant ν x) / radius x ∧
    (finiteMean (radius x + (k+1) + 2) x ν - timeConstant ν x) / radius x ≤
      (errorRat k : ℝ) + 1458 * (↑(k+1 : ℕ) : ℝ) / radius x := by
  have hb : radius x + 2 ≤ radius x + (k+1) + 2 := by omega
  have hJ : 0 < (radius x : ℝ) := Nat.cast_pos.mpr hx
  refine ⟨div_nonneg (sub_nonneg.mpr
    ((timeConstant_le_meanTime ν _).trans (meanTime_le_finiteMean ν hb))) hJ.le, ?_⟩
  rw [div_le_iff₀ hJ, add_mul, div_mul_cancel₀ _ hJ.ne']
  have hμ : timeConstant ν x = (radius x : ℝ) * planeTime ν (ray x) := by
    rw [← planeTime_point, ← recover_point hx, planeTime_smul, abs_of_pos hJ]
  rw [hμ]
  rcases exists_close_graphBound ν ⟨ray x, ray_norm hx⟩ k with hd | ⟨⟨z,b⟩, ⟨hz,hb',hn⟩,h⟩
  · have hd' : (radius x : ℝ) * 1458 ≤
        radius x * (planeTime ν (ray x) + errorRat k) :=
      mul_le_mul_of_nonneg_left hd hJ.le
    linarith [finiteMean_le ν hb, Nat.cast_nonneg (α := ℝ) (k+1)]
  · have hg : (radius x : ℝ) * graphBound ν (ray x) z b ≤
        radius x * (planeTime ν (ray x) + errorRat k) :=
      mul_le_mul_of_nonneg_left h hJ.le
    linarith [graph_to_window ν hx hz hb' hn]

/-- An executable choice of common minimum radius, independent of the law. -/
def windowStart (ε : ℚ) (hε : 0 < ε) : ℕ :=
  ⌊2 * 1458 * (↑(firstLevel (ε/2) (half_pos hε) + 1 : ℕ) : ℚ) / ε⌋₊ + 1

theorem windowStart_spec (ε : ℚ) (hε : 0 < ε) (ν : normalizedLaws)
    (hx : windowStart ε hε ≤ radius x) :
    let n := firstLevel (ε/2) (half_pos hε) + 1
    (finiteMean (radius x + n + 2) x ν - timeConstant ν x) / radius x < (ε : ℝ) := by
  let k := firstLevel (ε/2) (half_pos hε)
  have hx' : 0 < radius x := (Nat.succ_pos _).trans_le hx
  have hk : (errorRat k : ℝ) < (ε : ℝ) / 2 := by
    exact_mod_cast firstLevel_spec (ε/2) (by positivity)
  have hq : 2 * 1458 * (↑(k+1 : ℕ) : ℚ) / ε < radius x :=
    (Nat.lt_floor_add_one _).trans_le (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr hx)
  have he : 2 * 1458 * (↑(k+1 : ℕ) : ℝ) < (radius x : ℝ) * ε := by
    exact_mod_cast (div_lt_iff₀ hε).mp hq
  have hd : 1458 * (↑(k+1 : ℕ) : ℝ) / radius x < (ε : ℝ)/2 :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hx')).mpr (by linarith)
  exact (window_error ν hx' k).2.trans_lt (by linarith)

end ProofAtlas.FPP.Lattice

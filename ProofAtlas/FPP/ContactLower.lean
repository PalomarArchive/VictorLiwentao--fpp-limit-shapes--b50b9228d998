module

public import ProofAtlas.FPP.StripCuts
public import ProofAtlas.FPP.Tilt
public import ProofAtlas.FPP.Thresholds

/-! # A right-edge necessary condition for contact with the unit diamond
If the expected signed advance at one finite depth is too slow, the
exponential estimate rules out contact. This also covers the diagonal
and the two endpoint probabilities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

variable {p : ℝ≥0} {n B m k : ℕ} {y : Vertex} {c t γ : ℝ}

theorem summable_fast (ν : ProbabilityMeasure ℝ≥0) (ht : 0 < t) (hγ : 2*t < γ)
    (h : ∀ k : ℕ, tilt ν n B c t + ∑ e ∈ Finset.Icc 1 k, badTilt n c t γ e ≤ 1)
    {q : ℤ} (hd : t * ((n+c)*m - 2*q) + γ*k < 0) :
    (∑' j : ℕ, field ν (fast n B (m*j) (k*j) (q*j))) ≠ ∞ := by
  let d := t * ((n+c)*m - 2*q) + γ*k
  let r := ENNReal.ofReal (Real.exp d)
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr hd)
  have hb (j : ℕ) : field ν (fast n B (m*j) (k*j) (q*j)) ≤ r^j := by
    have htail := fast_bound ν n B ht hγ h (m*j) (k*j) (q*j)
    have he : tail n (m*j) (k*j) (q*j) c t γ = Real.exp d ^ j := by
      rw [tail, ← Real.exp_nat_mul]
      unfold d
      push_cast
      ring_nf
    rw [he] at htail
    have hle := ENNReal.ofReal_le_ofReal htail
    rw [prob,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_pow (Real.exp_pos d).le] at hle
    exact hle
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'

theorem law_barrier (p : ℝ≥0) (ht : 0 < t) (hγ : 2*t < γ)
    (h : ∀ k : ℕ, tilt (twoPoint p).val n B c t + ∑ e ∈ Finset.Icc 1 k, badTilt n c t γ e ≤ 1)
    (hy : time y = ↑(n*m : ℕ)) (hd : t * ((n+c)*m - 2*y.1) + γ*k < 0) :
    (↑(n*m+k : ℕ) : ℝ) ≤ lawTime (twoPoint p) (point y) := by
  have hf := ae_eventually_notMem (summable_fast _ ht hγ h hd)
  obtain ⟨w,⟨hw,ha⟩,hr⟩ := ((hf.and (twoCosts_ae p)).and
    (normalized_limit.ae_lawTime_ray (twoPoint p))).exists
  apply ge_of_tendsto (hr y)
  filter_upwards [hw, eventually_gt_atTop 0] with j hj hj'
  rw [le_div_iff₀ (Nat.cast_pos.mpr hj'), ← Nat.cast_mul,
    Nat.add_mul, Nat.mul_assoc]
  apply le_of_not_gt
  intro hc
  apply hj
  refine travel_fast ha B ?_ ?_ hc
  · simp only [time, Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,
      nsmul_eq_mul,Nat.cast_mul] at hy ⊢
    rw [← mul_add, hy]
    ring
  · simp [nsmul_eq_mul,mul_comm]

theorem right_zero (B : ℕ) (w : Environment) : right 0 B w = 0 := by
  have h := reach_le_right (x := 0) (n := 0) (w := w) B Reach.refl rfl le_rfl rfl
  exact le_antisymm (right_le ..) h

theorem barrier_direction {b : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (hc : c < b*n) (ht : 0 < t) (hγ : 2*t < γ) :
    ∃ (m : ℕ) (y : Vertex) (s : ℝ), 0 ≤ s ∧ s ≤ b ∧ time y = ↑(n*m : ℕ) ∧
      point y = (↑(n*m : ℕ) : ℝ) • diamondPoint s ∧
      t * ((n+c)*m - 2*y.1) + γ*↑(1:ℕ) < 0 := by
  have hp : 0 < 2*t*(b*n-c) := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((γ+2*t)/(2*t*(b*n-c)))
  have hMp : 0 < (M:ℝ) := lt_trans (div_pos (by linarith) hp) hM
  have hnM : 0 < (n:ℝ)*M := mul_pos (Nat.cast_pos.mpr hn) hMp
  let q := ⌊(n:ℝ)*M*(1+b)⌋
  have hlo : (n:ℝ)*M ≤ q := by
    have h : ((n*M:ℕ):ℤ) ≤ q := Int.le_floor.mpr (by
      push_cast
      exact le_mul_of_one_le_right hnM.le (by linarith))
    exact_mod_cast h
  have hhi : (q:ℝ) ≤ n*(M:ℝ)*(1+b) := Int.floor_le _
  let s := (q:ℝ)/(n*M) - 1
  refine ⟨2*M,base (n*(2*M)) q,s,?_,?_,time_base _ _,?_,?_⟩
  · exact sub_nonneg.mpr ((one_le_div hnM).mpr hlo)
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ hnM).mpr (by linarith))
  · ext <;> simp [point,base,diamondPoint,s] <;> field_simp; ring
  · have hq : (n:ℝ)*M*(1+b) < (q:ℝ) + 1 := Int.lt_floor_add_one _
    have hh := (div_lt_iff₀ hp).mp hM
    simp only [base,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hh,mul_lt_mul_of_pos_left hq ht]

theorem contact_right_lower (p : ℝ≥0) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint b) = 1) (n B : ℕ) :
    b*n ≤ ∫ w, rightScore n B w ∂field (twoPoint p).val := by
  by_cases hn : n = 0
  · simp [hn,rightScore,right_zero]
  by_contra! h
  obtain ⟨c,h₁,h₂⟩ := exists_between h
  obtain ⟨t,γ,ht,hγ,h⟩ := exists_tilt h₁
  obtain ⟨m,y,s,hs,hs',hy,hy',hd⟩ := barrier_direction (Nat.pos_of_ne_zero hn) hb.1 h₂ ht hγ
  have hl := law_barrier p ht hγ h hy hd
  have hu : lawTime (twoPoint p) (diamondPoint s) ≤ 1 :=
    (lawTime_diamond_mono (twoPoint p) hs hs').trans_eq hc
  rw [hy',lawTime_smul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one] at hl
  linarith only [hl,mul_le_of_le_one_right (Nat.cast_nonneg (n*m) (α := ℝ)) hu]

theorem slow_right_noncontact (p : ℝ≥0) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (h : (∫ w, rightScore n B w ∂field (twoPoint p).val) < b*n) :
    1 < lawTime (twoPoint p) (diamondPoint b) :=
  lt_of_le_of_ne (one_le_twoPoint p hb) fun he ↦
    h.not_ge (contact_right_lower p hb he.symm n B)

end Oriented

end ProofAtlas.FPP.Lattice

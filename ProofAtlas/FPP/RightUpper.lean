module

public import ProofAtlas.FPP.Thresholds
public import ProofAtlas.FPP.RightLimit
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Upper-tail control for the right edge

A path from the left half-line to a fast endpoint starts at most n
sites to the left. Test the uniform shape theorem at finitely many
translated origins, one per interval of length approximately n/M.
The displacement of the start from its translated origin costs
arbitrarily little compared with the excess of time at a noncontact
direction. Stationarity suffices for the finite union bound.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented

theorem Reach.travel_le {x y : Vertex} {w : Environment} (h : Reach w x y) :
    travel y w ≤ travel x w + ((time y : ℝ) - time x) := by
  induction h with
  | refl => simp
  | @step y z _ hd ht ho ih =>
    have hh : travel z w ≤ travel y w + 1 := by
      simpa only [travel, ho, NNReal.coe_add, NNReal.coe_one] using
        NNReal.coe_le_coe.mpr (passage_step w hd)
    rw [ht]
    push_cast
    linarith

def goodBox (ν : AdmissibleLaw) (η : ℝ) (n : ℕ) : Set Environment :=
  {w | ∀ z : Vertex, radius z ≤ n → |travel z w - lawTime ν (point z)| ≤ η*n}

theorem goodBox_measurable (ν : AdmissibleLaw) (η : ℝ) (n : ℕ) :
    MeasurableSet (goodBox ν η n) := by
  simp only [goodBox, ofPred_forall, ← Real.norm_eq_abs]
  exact MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le ((travel_measurable z).sub_const _).norm measurable_const

theorem goodBox_error (ν : AdmissibleLaw) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ (field ν.val).real (goodBox ν η n)ᶜ) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ field ν.val (goodBox ν η n)ᶜ) atTop (𝓝 0) := by
    rw [← measure_empty (μ := field ν.val)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun n ↦ (goodBox_measurable ν η n).compl)
    filter_upwards [normalized_limit.ae_lawTime ν] with w hw
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hw.box one_pos hη)] with n hn
    have hm : w ∈ goodBox ν η n :=
      fun z hz ↦ hn z (by rw [one_mul]; exact_mod_cast hz)
    simp [hm]
  simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

def anchor (n M j : ℕ) : Vertex :=
  let r : ℤ := j*(n/M+1 : ℕ)
  (-r,r)

private theorem exists_anchor {x : Vertex} {n M : ℕ} (hM : 0 < M)
    (hx : time x = 0) (hx' : x.1 ≤ 0) (hu : x.2 ≤ n) :
    ∃ j ∈ Finset.range (M+1), time (anchor n M j) = 0 ∧
      (anchor n M j).1 ≤ 0 ∧ (anchor n M j).2 ≤ x.2 ∧ radius (x-anchor n M j) ≤ n/M := by
  let m := n/M+1
  let j := x.2.toNat / m
  have hm : 0 < m := Nat.succ_pos _
  have hj : j < M := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    have hv : n < m*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
    rw [mul_comm] at hv
    omega
  have hl : j*m ≤ x.2.toNat := Nat.div_mul_le_self _ _
  have hh : x.2.toNat < (j+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hh
  have ht : (anchor n M j).2 = (↑(j*m) : ℤ) := by simp [anchor,m]
  have ha : (anchor n M j).1 = -(↑(j*m) : ℤ) := by simp [anchor,m]
  unfold time at hx
  refine ⟨j,Finset.mem_range.mpr (by omega),?_,?_,?_,?_⟩
  · unfold time; omega
  · omega
  · omega
  · simp only [radius, Prod.fst_sub, Prod.snd_sub]
    have hv : m = n/M+1 := rfl
    omega

private theorem fast_endpoint {z : Vertex} {n : ℕ} {s : ℝ} (ν : AdmissibleLaw)
    (hn : 0 < n) (hs : 0 ≤ s) (ht : time z = n)
    (hz : s*n ≤ 2*(z.1 : ℝ)-n) :
    lawTime ν (diamondPoint s)*n ≤ lawTime ν (point z) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let t := (2*(z.1 : ℝ)-n)/n
  have hst : s ≤ t := (le_div_iff₀ hp).mpr hz
  have ht' : (z.1 : ℝ) + z.2 = n := by exact_mod_cast ht
  have he : point z = (n : ℝ) • diamondPoint t := by
    ext <;> simp [point, diamondPoint, t] <;> field_simp <;> linarith
  rw [he, lawTime_smul, abs_of_pos hp, mul_comm]
  exact mul_le_mul_of_nonneg_left (lawTime_diamond_mono ν hs hst) hp.le

private theorem near_start (ν : AdmissibleLaw) {η : ℝ} (hη : 0 < η)
    {n M : ℕ} (hM : (momentScale ν.val : ℝ)*1458 ≤ η*M)
    {z : Vertex} (hz : radius z ≤ n/M) :
    lawTime ν (point z) ≤ η*n := by
  have h : (M : ℝ)*radius z ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left M hz).trans (Nat.mul_div_le n M)
  unfold lawTime
  refine (mul_le_mul_of_nonneg_left (planeTime_le_norm _ _) (NNReal.coe_nonneg _)).trans ?_
  rw [point_norm, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hη.le

private theorem cover_fast (ν : AdmissibleLaw) {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s)
    (hg : 1+3*η < lawTime ν (diamondPoint s)) {n M : ℕ} (hn : 0 < n) (hp : 0 < M)
    (hM : (momentScale ν.val : ℝ)*1458 ≤ η*M) :
    {w | s*n ≤ rightScore n 0 w} ⊆
      ⋃ j ∈ Finset.range (M+1), shift (anchor n M j) ⁻¹' (goodBox ν η n)ᶜ := by
  intro w hw
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change s*n ≤ 2*(right n 0 w : ℝ) - n at hw
  have hR : 0 < right n 0 w := by
    have hr : 0 < (right n 0 w : ℝ) := by linarith [mul_nonneg hs hn'.le]
    exact_mod_cast hr
  obtain h | ⟨x,y,hx,hx',h,hy,hy'⟩ := right_attained n 0 w
  · omega
  have hc := h.coordinates
  have hu : x.2 ≤ n := by unfold time at hy; omega
  obtain ⟨j,hj,ha,ha',hd,hr⟩ := exists_anchor hp hx hx' hu
  refine mem_biUnion hj ?_
  let a := anchor n M j
  change shift a w ∉ goodBox ν η n
  intro hgood
  have hty : time (y-a) = n := by
    simp only [time, Prod.fst_sub, Prod.snd_sub] at hy ha ⊢
    unfold a
    omega
  have htx : time (x-a) = 0 := by
    simp only [time, Prod.fst_sub, Prod.snd_sub] at hx ha ⊢
    unfold a
    omega
  have hz : radius (y-a) ≤ n := by
    simp only [a, radius, Prod.fst_sub, Prod.snd_sub, time] at hty ⊢
    omega
  have hfast : s*n ≤ 2*((y-a).1 : ℝ)-n := by
    have he : (right n 0 w : ℝ) ≤ ((y-a).1 : ℝ) := by
      exact_mod_cast (show right n 0 w ≤ (y-a).1 by simp only [Prod.fst_sub,a]; omega)
    linarith
  have h₁ := fast_endpoint ν hn hs hty hfast
  have h₂ := (abs_le.mp (hgood (y-a) hz)).1
  have h₃ := (h.shifted a).travel_le
  rw [hty, htx, Int.cast_natCast, Int.cast_zero, sub_zero] at h₃
  have h₄ := (abs_le.mp (hgood (x-a) (hr.trans (Nat.div_le_self _ _)))).2
  have h₅ := near_start ν hη hM hr
  change lawTime ν (point (x-a)) ≤ η*n at h₅
  linarith [mul_lt_mul_of_pos_right hg hn']

/-- A noncontact direction rules out reaching its speed with a probability
bounded away from zero, for a half-line of possible starting sites. -/
theorem rightScore_upper (ν : AdmissibleLaw) {s : ℝ} (hs : 0 ≤ s)
    (hg : 1 < lawTime ν (diamondPoint s)) :
    Tendsto (fun n : ℕ ↦ (field ν.val).real {w | s*n ≤ rightScore n 0 w}) atTop (𝓝 0) := by
  let η := (lawTime ν (diamondPoint s)-1)/4
  have hη : 0 < η := by unfold η; linarith
  have hg' : 1 + 3*η < lawTime ν (diamondPoint s) := by unfold η; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt ((momentScale ν.val : ℝ)*1458/η)
  have hp : 0 < M := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hM)
  have hM' : (momentScale ν.val : ℝ)*1458 ≤ η*M := by
    rw [mul_comm η]; exact ((div_lt_iff₀ hη).mp hM).le
  have ht := (goodBox_error ν hη).const_mul (((M+1 : ℕ) : ℝ))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (j : ℕ) : (field ν.val).real (shift (anchor n M j) ⁻¹' (goodBox ν η n)ᶜ) =
      (field ν.val).real (goodBox ν η n)ᶜ := by
    rw [Measure.real, (shift_measurePreserving ν.val _).measure_preimage
      (goodBox_measurable ..).compl.nullMeasurableSet]
    rfl
  refine (measureReal_mono (cover_fast ν hη hs hg' hn hp hM') (measure_ne_top _ _)).trans ?_
  apply (measureReal_biUnion_finset_le _ _).trans
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]

end ProofAtlas.FPP.Lattice.Oriented

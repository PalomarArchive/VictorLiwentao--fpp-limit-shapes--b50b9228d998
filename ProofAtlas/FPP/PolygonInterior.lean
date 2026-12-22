module

public import ProofAtlas.FPP.InfiniteSupport

/-! # Every computed rational hull contains an open neighborhood of zero -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation Rounding

private theorem axial_segment {K : Set Plane} (hc : Convex ℝ K) (h0 : 0 ∈ K)
    {x : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a • x ∈ K) (h₂ : b • (-x) ∈ K)
    {t : ℝ} (ht : |t| ≤ min a b) : t • x ∈ K := by
  rcases le_total 0 t with hp | hp
  · have h : t/a ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hp ha.le, (div_le_one ha).mpr
        ((le_abs_self t).trans (ht.trans (min_le_left _ _)))⟩
    simpa only [smul_smul,div_mul_cancel₀ _ ha.ne'] using hc.smul_mem_of_zero_mem h0 h₁ h
  have h : -t/b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (neg_nonneg.mpr hp) hb.le, (div_le_one hb).mpr
      ((neg_le_abs t).trans (ht.trans (min_le_right _ _)))⟩
  simpa only [smul_smul,div_mul_cancel₀ _ hb.ne',neg_smul,smul_neg,neg_neg] using
    hc.smul_mem_of_zero_mem h0 h₂ h

private theorem axial_interior {K : Set Plane} (hc : Convex ℝ K) (h0 : 0 ∈ K)
    (hx : ∃ a : ℝ, 0 < a ∧ a • ((1,0):Plane) ∈ K)
    (hx' : ∃ b : ℝ, 0 < b ∧ b • (-((1,0):Plane)) ∈ K)
    (hy : ∃ c : ℝ, 0 < c ∧ c • ((0,1):Plane) ∈ K)
    (hy' : ∃ d : ℝ, 0 < d ∧ d • (-((0,1):Plane)) ∈ K) : 0 ∈ interior K := by
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hx'
  obtain ⟨c,hc',h₃⟩ := hy
  obtain ⟨d,hd,h₄⟩ := hy'
  let r := min (min a b) (min c d)
  have hr : 0 < r := lt_min (lt_min ha hb) (lt_min hc' hd)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨r/2,half_pos hr,?_⟩
  intro z hz
  simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hz
  have hz₁ : |2*z.1| ≤ min a b := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_trans (by linarith [hz.1] : 2*|z.1| ≤ r) (min_le_left _ _)
  have hz₂ : |2*z.2| ≤ min c d := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_trans (by linarith [hz.2] : 2*|z.2| ≤ r) (min_le_right _ _)
  have h := hc (axial_segment hc h0 ha hb h₁ h₂ hz₁) (axial_segment hc h0 hc' hd h₃ h₄ hz₂)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert h using 1
  ext <;> simp

variable {s : State} {n : ℕ} {c : {c // c ∈ enumerate (n+1)}}

private theorem axial_point (h : Represents s.code c.val) (p : Grid (n+1)) (u : Plane)
    (he : (direction (Nat.succ_pos n) p).val = u) :
    ∃ a : ℝ, 0 < a ∧ a • u ∈ rationalHull (meshPolygon c.val) := by
  subst u
  let v := direction (Nat.succ_pos n) p
  have hl : lawTime (edgeLaw (X s.code)) v.val ≤ 2*(upperRat c.val p : ℝ) := by
    rw [upperRat_eq (Nat.succ_pos n) c,decode_represents s.ok _ c h,half_time s.ok]
    exact mul_le_mul_of_nonneg_left (planeTime_le_upper ..) (by norm_num)
  have hp := zero_lt_one.trans_le (v.property.ge.trans (((X_bounded s.ok).norm_le _).trans hl))
  refine ⟨_,inv_pos.mpr hp, ?_⟩
  rw [← cast_radialPoint (Nat.succ_pos n)]
  exact subset_convexHull ℝ _ ⟨_,Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)),rfl⟩

theorem meshPolygon_interior (h : Represents s.code c.val) :
    (0:Plane) ∈ interior (rationalHull (meshPolygon c.val)) := by
  let p : Numerator (n+1) := ⟨↑(n+1:ℕ),by constructor <;> omega⟩
  let m : Numerator (n+1) := ⟨-↑(n+1:ℕ),by constructor <;> omega⟩
  let o : Numerator (n+1) := ⟨0,by constructor <;> omega⟩
  apply axial_interior (convex_convexHull ℝ _) (zero_mem_meshPolygon _)
  · apply axial_point (c := c) h ⟨(p,o),by simp [p,o]; omega⟩
    ext <;> simp [direction,p,o]
    positivity
  · apply axial_point (c := c) h ⟨(m,o),by simp [m,o]; rw [abs_of_nonpos (by omega)]; omega⟩
    ext <;> simp [direction,m,o]
    rw [div_eq_iff (by positivity)]; ring
  · apply axial_point (c := c) h ⟨(o,p),by simp [p,o]; omega⟩
    ext <;> simp [direction,p,o]
    positivity
  · apply axial_point (c := c) h ⟨(o,m),by simp [m,o]; rw [abs_of_nonpos (by omega)]; omega⟩
    ext <;> simp [direction,m,o]
    rw [div_eq_iff (by positivity)]; ring

theorem stagePolygon_interior (s : State) (ε : ℚ) (hε : 0 < ε) :
    (0:Plane) ∈ interior (rationalHull (stagePolygon s ε hε)) := by
  let t := Encodable.choose (accurate_exists s ε hε)
  have ht : Accurate s ε t := Encodable.choose_spec (accurate_exists s ε hε)
  exact meshPolygon_interior (s := s) (c := ⟨t.2,ht.1⟩) ht.2.1

theorem approximateBody_interior (ε : ℚ) (hε : 0 < ε) :
    (0:Plane) ∈ interior (rationalHull (approximateBody ε hε)) :=
  stagePolygon_interior ..

end ProofAtlas.FPP.Exclusion

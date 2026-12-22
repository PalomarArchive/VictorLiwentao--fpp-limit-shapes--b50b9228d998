module

public import ProofAtlas.FPP.StageSearch
public import ProofAtlas.FPP.LayerMetric
public import Mathlib.Analysis.Convex.Topology

/-! # Computing inscribed rational polygons for the finite stages -/

@[expose] public section
open Filter Topology Set Metric ProofAtlas.FPP.Lattice

namespace ProofAtlas.FPP.Exclusion

open Interpolation Rounding Atoms

noncomputable def rationalHull (S : Finset (ℚ × ℚ)) : Set Plane :=
  convexHull ℝ (castPoint '' (S : Set _))

theorem rationalHull_compact (S : Finset (ℚ × ℚ)) : IsCompact (rationalHull S) :=
  (S.finite_toSet.image _).isCompact_convexHull ℝ

variable {n : ℕ}

def radialPoint (c : Counts n) (p : Grid n) : ℚ × ℚ :=
  (((p.val.1.val:ℚ)/n)/(2*upperRat c p), ((p.val.2.val:ℚ)/n)/(2*upperRat c p))

def meshPolygon (c : Counts n) : Finset (ℚ × ℚ) :=
  insert 0 (Finset.univ.image (radialPoint c))

theorem zero_mem_meshPolygon (c : Counts n) : (0:Plane) ∈ rationalHull (meshPolygon c) := by
  refine subset_convexHull ℝ _ ⟨0, Finset.mem_insert_self .., ?_⟩
  simp [castPoint]

theorem cast_radialPoint (hn : 0 < n) (c : Counts n) (p : Grid n) :
    castPoint (radialPoint c p) =
      (2*(upperRat c p : ℝ))⁻¹ • (direction hn p).val := by
  ext <;> simp [castPoint,radialPoint,direction,div_eq_mul_inv,mul_comm]

private theorem mesh_error_le (n : ℕ) :
    1/((n+1:ℕ):ℝ) ≤ (errorRat n:ℝ) := by
  obtain ⟨π,p,h⟩ := width_attained n
  rw [errorRat_eq,eta,Rat.cast_add,h]
  refine le_add_of_le_of_nonneg ?_ (gap_nonneg _ _ _)
  rw [Rat.cast_div,Rat.cast_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num

section Approximation

variable {s : State} {c : {c // c ∈ enumerate (n+1)}} (h : Represents s.code c.val)

include h

private theorem upper_radial (p : Grid (n+1)) :
    let u := direction (Nat.succ_pos n) p
    let ν := edgeLaw (X s.code)
    lawTime ν u.val ≤ 2*(upperRat c.val p : ℝ) ∧
    1 ≤ 2*(upperRat c.val p : ℝ) := by
  dsimp only
  have hl : lawTime (edgeLaw (X s.code)) (direction (Nat.succ_pos n) p).val ≤
      2*(upperRat c.val p : ℝ) := by
    rw [upperRat_eq (Nat.succ_pos n) c,decode_represents s.ok _ c h,half_time s.ok]
    exact mul_le_mul_of_nonneg_left (planeTime_le_upper ..) (by norm_num)
  exact ⟨hl,((direction (Nat.succ_pos n) p).property.ge.trans
    ((X_bounded s.ok).norm_le _)).trans hl⟩

theorem meshPolygon_subset :
    rationalHull (meshPolygon c.val) ⊆ limitShape (edgeLaw (X s.code)) := by
  apply convexHull_min _ (limitShape_convex _)
  rintro x ⟨q,hq,rfl⟩
  rcases Finset.mem_insert.mp hq with rfl | hq
  · rw [show castPoint 0 = 0 by simp [castPoint]]
    exact interior_subset (zero_interior_limitShape _)
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hl,hp⟩ := upper_radial h p
  have hd := zero_lt_one.trans_le hp
  rw [cast_radialPoint (Nat.succ_pos n)]
  change lawTime _ _ ≤ 1
  rw [lawTime_smul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd,mul_one]
  exact hl

private theorem upper_snap (u : Direction) :
    2 * (upperRat c.val (snap (n+1) u) : ℝ) ≤
      lawTime (edgeLaw (X s.code)) u.val + 2*(errorRat n : ℝ) := by
  let p := snap (n+1) u
  let y := direction (Nat.succ_pos n) p
  let π := decode (Nat.succ_pos n) c
  have hd : dist y.val u.val ≤ 1/((n+1:ℕ):ℝ) := snap_error _ _
  have hl := (abs_le.mp (planeTime_lipschitz π y.val u.val)).2
  have hw := table_width n ⟨π,decode_isRow (Nat.succ_pos n) c⟩ p
  rw [table_hi,table_lo] at hw
  change upper π y (n+1) - lower π y (n+1) ≤ width n at hw
  rw [upperRat_eq (Nat.succ_pos n) c,half_time s.ok,← decode_represents s.ok _ c h,
    errorRat_eq,eta,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat,
    Rat.cast_natCast]
  change 2 * upper π y (n+1) ≤ 2 * planeTime π u.val +
    2 * (2 * 1458 / ((n+1:ℕ):ℝ) + (width n : ℝ))
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd, hl, hw, lower_le_planeTime π y (n+1), dist_nonneg (x := y.val) (y := u.val)]


private theorem approximate_ray (x : Plane) (hx : x ∈ limitShape (edgeLaw (X s.code))) :
    ∃ y ∈ rationalHull (meshPolygon c.val), dist x y ≤ 3 * (errorRat n:ℝ) := by
  let E := (errorRat n:ℝ)
  have hE : 0 < E := (by positivity : 0 < 1/((n+1:ℕ):ℝ)).trans_le (mesh_error_le n)
  by_cases h0 : x = 0
  · exact ⟨0,zero_mem_meshPolygon _,by rw [h0,dist_self]; exact mul_nonneg (by norm_num) hE.le⟩
  let t := ‖x‖
  have ht : 0 < t := norm_pos_iff.mpr h0
  have ht' : t ≤ 1 := ((X_bounded s.ok).norm_le x).trans hx
  let u : Direction := ⟨t⁻¹ • x,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'⟩
  have he : x = t • u.val := (smul_inv_smul₀ ht.ne' x).symm
  let p := snap (n+1) u
  let v := direction (Nat.succ_pos n) p
  let d := 2 * (upperRat c.val p:ℝ)
  let a := t / (1 + 2*E)
  have hd : 0 < d := zero_lt_one.trans_le (upper_radial h p).2
  have hb : t * d ≤ 1 + 2*E := by
    have htμ : t * lawTime (edgeLaw (X s.code)) u.val ≤ 1 := by
      rw [← abs_of_pos ht,← lawTime_smul,← he]
      exact hx
    refine (mul_le_mul_of_nonneg_left (upper_snap h u) ht.le).trans ?_
    rw [mul_add]
    exact add_le_add htμ (mul_le_of_le_one_left (by positivity) ht')
  refine ⟨a • v.val,?_,?_⟩
  · have hp : d⁻¹ • v.val ∈ rationalHull (meshPolygon c.val) := by
      refine subset_convexHull ℝ _ ⟨radialPoint c.val p,?_,cast_radialPoint (Nat.succ_pos n) _ _⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hmul : a*d ≤ 1 := by
      unfold a
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]
      exact hb
    have hg := (convex_convexHull ℝ _).smul_mem_of_zero_mem (zero_mem_meshPolygon c.val) hp
      (show a*d ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg (by unfold a; positivity) hd.le,hmul⟩)
    rwa [smul_smul,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one] at hg
  · have hdist : dist u.val v.val ≤ E := by
      rw [dist_comm]
      exact (snap_error (Nat.succ_pos n) u).trans (mesh_error_le _)
    have hsub : 0 ≤ t - a := sub_nonneg.mpr (div_le_self ht.le (by linarith))
    have hsub' : t - a ≤ 2*E := by
      unfold a
      rw [sub_le_comm,le_div_iff₀ (by positivity)]
      nlinarith
    rw [he]
    refine (dist_triangle _ (t • v.val) _).trans ?_
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm (t • v.val),
      ← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hsub,v.property,mul_one]
    change _ ≤ 3*E
    linarith only [hsub',(mul_le_of_le_one_left dist_nonneg ht').trans hdist]

theorem meshPolygon_error :
    hausdorffDist (rationalHull (meshPolygon c.val)) (limitShape (edgeLaw (X s.code))) ≤
      3 * (errorRat n : ℝ) := by
  have hE : 0 ≤ (errorRat n:ℝ) := (by positivity : 0 ≤ 1/((n+1:ℕ):ℝ)).trans (mesh_error_le n)
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ (approximate_ray h)
  exact fun x hx => ⟨x,meshPolygon_subset h hx,by rw [dist_self]; positivity⟩

end Approximation


abbrev PolygonTrial := Σ n : ℕ, Counts (n+1)

def Accurate (s : State) (ε : ℚ) (t : PolygonTrial) : Prop :=
  t.2 ∈ enumerate (t.1+1) ∧ Represents s.code t.2 ∧ 3 * errorRat t.1 ≤ ε

instance (s : State) (ε : ℚ) : DecidablePred (Accurate s ε) := by
  intro t
  unfold Accurate
  infer_instance

theorem accurate_exists (s : State) (ε : ℚ) (hε : 0 < ε) :
    ∃ t : PolygonTrial, Accurate s ε t := by
  have ht : Tendsto (fun n => 3 * (errorRat n:ℝ)) atTop (𝓝 0) := by
    simpa using errorRat_tendsto.const_mul 3
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (Rat.cast_pos.mpr hε)))
  obtain ⟨m,hm,_,c,hc,hr⟩ := realize s.ok (N+1)
  cases m with
  | zero => omega
  | succ n =>
    have he : 3 * (errorRat n:ℝ) < (ε:ℝ) := hN n (Nat.succ_le_succ_iff.mp hm)
    exact ⟨⟨n,c⟩,hc,hr,by exact_mod_cast he.le⟩

/-- The returned finite rational set generates an inscribed polygon by convex hull. -/
def stagePolygon (s : State) (ε : ℚ) (hε : 0 < ε) : Finset (ℚ × ℚ) :=
  meshPolygon (Encodable.choose (accurate_exists s ε hε)).2

theorem stagePolygon_nonempty (s : State) (ε : ℚ) (hε : 0 < ε) :
    (rationalHull (stagePolygon s ε hε)).Nonempty :=
  ⟨0,zero_mem_meshPolygon _⟩

theorem stagePolygon_subset (s : State) (ε : ℚ) (hε : 0 < ε) :
    rationalHull (stagePolygon s ε hε) ⊆ limitShape (edgeLaw (X s.code)) := by
  let t := Encodable.choose (accurate_exists s ε hε)
  have ht : Accurate s ε t := Encodable.choose_spec (accurate_exists s ε hε)
  exact meshPolygon_subset (s := s) (c := ⟨t.2,ht.1⟩) ht.2.1

theorem stagePolygon_error (s : State) (ε : ℚ) (hε : 0 < ε) :
    hausdorffDist (rationalHull (stagePolygon s ε hε)) (limitShape (edgeLaw (X s.code))) ≤
      (ε:ℝ) := by
  let t := Encodable.choose (accurate_exists s ε hε)
  have ht : Accurate s ε t := Encodable.choose_spec (accurate_exists s ε hε)
  refine (meshPolygon_error (s := s) (c := ⟨t.2,ht.1⟩) ht.2.1).trans ?_
  exact_mod_cast ht.2.2

end ProofAtlas.FPP.Exclusion

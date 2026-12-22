module

public import ProofAtlas.FPP.Polar
public import ProofAtlas.FPP.StagePolygon
public import Mathlib.Analysis.Convex.KreinMilman

/-! # Computing the polar of a rational polygon

An extreme point of the bounded intersection of the polar half-planes
has two linearly independent active constraints. Their intersection is
rational, and feasibility is decidable in rational arithmetic.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice
open Exclusion Atoms Metric Set Filter Topology

def polarCross (a b : ℚ × ℚ) : ℚ × ℚ :=
  let d := a.1*b.2 - a.2*b.1
  ((b.2 - a.2) / d, (a.1 - b.1) / d)

def polarVertices (S : Finset (ℚ × ℚ)) : Finset (ℚ × ℚ) :=
  insert 0 (((S ×ˢ S).image (fun p => polarCross p.1 p.2)).filter
    fun q => ∀ a ∈ S, a.1*q.1 + a.2*q.2 ≤ 1)

theorem polarVertices_nonempty (S : Finset (ℚ × ℚ)) (_h : (0:Plane) ∈ interior (rationalHull S)) :
    (polarVertices S).Nonempty := Finset.insert_nonempty _ _

theorem polarBody_convex (K : Set Plane) : Convex ℝ (polarBody K) := by
  intro x hx y hy r s hr hs he a ha
  rw [coord_comm]
  exact convex_halfSpace_le (coord a).isLinear 1
    (show coord a x ≤ 1 from (coord_comm a x).trans_le (hx a ha))
    (show coord a y ≤ 1 from (coord_comm a y).trans_le (hy a ha)) hr hs he

theorem polarBody_compact {K : Set Plane} (h : (0 : Plane) ∈ interior K) :
    IsCompact (polarBody K) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine (isCompact_closedBall (0:Plane) (1/r)).of_isClosed_subset ?_ ?_
  · have he : polarBody K = ⋂ a ∈ K, {x | coord a x ≤ 1} := by
      ext x
      simp only [polarBody,mem_iInter,mem_ofPred_eq,coord_comm x]
    rw [he]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (coord a).continuous_of_finiteDimensional continuous_const
  intro x hx
  have h₁ := hx (r,0) (hb (by simp [mem_closedBall,Prod.norm_def,abs_of_pos hr,hr.le]))
  have h₂ := hx (-r,0) (hb (by simp [mem_closedBall,Prod.norm_def,abs_of_pos hr,hr.le]))
  have h₃ := hx (0,r) (hb (by simp [mem_closedBall,Prod.norm_def,abs_of_pos hr,hr.le]))
  have h₄ := hx (0,-r) (hb (by simp [mem_closedBall,Prod.norm_def,abs_of_pos hr,hr.le]))
  simp only [coord_apply] at h₁ h₂ h₃ h₄
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le,
    neg_le_iff_add_nonneg]
  constructor <;> constructor <;> field_simp <;> linarith

variable {S : Finset (ℚ × ℚ)} {x : Plane}

theorem mem_polar_rationalHull :
    x ∈ polarBody (rationalHull S) ↔ ∀ a ∈ S, coord (castPoint a) x ≤ 1 := by
  constructor
  · intro h a ha
    rw [coord_comm]
    exact h _ (subset_convexHull ℝ _ ⟨a,ha,rfl⟩)
  intro h u hu
  refine convexHull_min ?_ (convex_halfSpace_le (coord x).isLinear 1) hu
  rintro _ ⟨a,ha,rfl⟩
  exact (coord_comm _ _).trans_le (h _ ha)

private theorem polar_shift (hx : x ∈ polarBody (rationalHull S)) (d : Plane)
    (hd : ∀ a ∈ S, coord (castPoint a) x = 1 → coord (castPoint a) d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ polarBody (rationalHull S) := by
  simp only [mem_polar_rationalHull]
  apply (eventually_all_finset S).mpr
  intro a ha
  rcases (mem_polar_rationalHull.mp hx a ha).eq_or_lt with he | he
  · simp only [map_add, map_smul, hd a ha he,he,smul_eq_mul,mul_zero,add_zero]
    exact Eventually.of_forall fun _ => le_rfl
  have hc : Continuous (fun t : ℝ => coord (castPoint a) (x + t • d)) :=
    (coord _).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  exact ((hc.tendsto 0).eventually (gt_mem_nhds (by simpa using he :
    coord (castPoint a) (x + (0:ℝ) • d) < 1))).mono fun _ ht => le_of_lt ht

private theorem transverse (hx : x ∈ (polarBody (rationalHull S)).extremePoints ℝ)
    {d : Plane} (hd : d ≠ 0) :
    ∃ a ∈ S, coord (castPoint a) x = 1 ∧ coord (castPoint a) d ≠ 0 := by
  by_contra! hn
  have hp := polar_shift hx.1 d hn
  have hm := polar_shift hx.1 (-d) (fun a ha he => by rw [map_neg, hn a ha he, neg_zero])
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hm⟩ := (ht₀.and
    ((hp.and hm).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  have hx' : x ∈ openSegment ℝ (x + t • d) (x + t • -d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext <;> simp <;> ring
  exact (smul_ne_zero (show 0 < t from ht).ne' hd)
    (add_eq_left.mp (hx.2 hp hm hx'))


private theorem polar_cross_eq {a b : ℚ × ℚ}
    (ha : coord (castPoint a) x = 1) (hb : coord (castPoint b) x = 1)
    (h : coord (castPoint b) (-(castPoint a).2, (castPoint a).1) ≠ 0) :
    castPoint (polarCross a b) = x := by
  simp only [coord_apply,castPoint] at ha hb h
  have hd : (a.1:ℝ)*b.2 - a.2*b.1 ≠ 0 := by
    intro he
    apply h
    linarith
  ext <;> simp only [castPoint,polarCross,Rat.cast_div,Rat.cast_sub,Rat.cast_mul]
  · rw [div_eq_iff hd]
    linear_combination -(b.2:ℝ) * ha + (a.2:ℝ) * hb
  · rw [div_eq_iff hd]
    linear_combination (b.1:ℝ) * ha - (a.1:ℝ) * hb

private theorem polarExtreme
    (hx : x ∈ (polarBody (rationalHull S)).extremePoints ℝ) :
    x ∈ castPoint '' (polarVertices S : Set (ℚ × ℚ)) := by
  obtain ⟨a,ha,hax,hd⟩ := transverse hx (show ((1,0):Plane) ≠ 0 by simp)
  have hv : (-(castPoint a).2,(castPoint a).1) ≠ (0:Plane) := by
    intro h
    apply hd
    simp [coord_apply,show (castPoint a).1 = 0 from congrArg Prod.snd h]
  obtain ⟨b,hb,hbx,hv'⟩ := transverse hx hv
  have he := polar_cross_eq hax hbx hv'
  refine ⟨polarCross a b,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_,?_⟩), he⟩
  · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  intro p hp
  have hc := mem_polar_rationalHull.mp hx.1 p hp
  rw [← he,coord_apply,castPoint,castPoint] at hc
  dsimp at hc
  exact_mod_cast hc

theorem polarVertices_eq (S : Finset (ℚ × ℚ)) (h : (0:Plane) ∈ interior (rationalHull S)) :
    polarBody (rationalHull S) = rationalHull (polarVertices S) := by
  apply Set.Subset.antisymm
  · have hkm := closure_convexHull_extremePoints (polarBody_compact h) (polarBody_convex _)
    rw [← hkm]
    apply closure_minimal _ (rationalHull_compact _).isClosed
    exact convexHull_mono (fun _ hx => polarExtreme hx)
  · refine convexHull_min ?_ (polarBody_convex _)
    rintro _ ⟨q,hq,rfl⟩
    apply mem_polar_rationalHull.mpr
    intro a ha
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [castPoint,coord_apply]
    have hh := (Finset.mem_filter.mp hq).2 a ha
    rw [coord_apply,castPoint,castPoint]
    dsimp
    exact_mod_cast hh

end ProofAtlas.FPP.Lattice

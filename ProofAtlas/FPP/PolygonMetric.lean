module

public import ProofAtlas.FPP.SquareSupport

/-!
# Exact one-norm Hausdorff distances of rational polygons

Evaluate both directed support differences on four lists of rational
breakpoints. Separation from a one-norm ball gives the upper estimate,
and testing a maximizing direction on a pair of nearby points gives the
lower estimate.
-/

@[expose] public section
open Set Metric ProofAtlas.FPP.Exclusion
namespace ProofAtlas.FPP.Lattice.PolyEval
open Atoms

def metricRat (A B : Finset (ℚ × ℚ)) (ha : A.Nonempty) (hb : B.Nonempty) : ℚ :=
  max 0 (max (direct A B ha hb) (direct B A hb ha))

variable {A B : Finset (ℚ × ℚ)}

private theorem nearby {e : ℝ} (he : 0 ≤ e)
    (h : Supported (rationalHull A) (rationalHull B) e) :
    ∀ x ∈ rotate '' rationalHull A, ∃ y ∈ rotate '' rationalHull B, dist x y ≤ e := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hb'⟩ := near_of_support (convex_convexHull ℝ _)
    (rationalHull_compact B) he (fun x => h x a ha)
  exact ⟨_,mem_image_of_mem _ hb,hb'⟩

theorem d₁_le_metricRat (ha : A.Nonempty) (hb : B.Nonempty) :
    d₁ (rationalHull A) (rationalHull B) ≤ (metricRat A B ha hb:ℝ) := by
  rw [metricRat,Rat.cast_max,Rat.cast_zero,Rat.cast_max]
  exact hausdorffDist_le_of_mem_dist (le_max_left ..)
    (nearby (le_max_left ..) ((direct_le ha hb).mp ((le_max_left ..).trans (le_max_right ..))))
    (nearby (le_max_left ..) ((direct_le hb ha).mp ((le_max_right ..).trans (le_max_right ..))))

private theorem coord_dist (x : Direction) (a b : Plane) :
    coord a x.val - coord b x.val ≤ dist (rotate a) (rotate b) := by
  have h := x.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hx : |x.val.1| ≤ 1 := (le_max_left ..).trans h.le
  have hy : |x.val.2| ≤ 1 := (le_max_right ..).trans h.le
  have aux {u : ℝ} (hu : |u| ≤ 1) (z : ℝ) : z*u ≤ |z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu)
  rw [coord_apply,coord_apply,rotate_dist]
  linarith only [aux hx (a.1-b.1),aux hy (a.2-b.2)]

private theorem direct_le_d₁ (ha : A.Nonempty) (hb : B.Nonempty) :
    (direct A B ha hb:ℝ) ≤ d₁ (rationalHull A) (rationalHull B) := by
  have hne (S : Finset (ℚ × ℚ)) (hs : S.Nonempty) :
      (rotate '' rationalHull S).Nonempty := by
    obtain ⟨p,hp⟩ := hs
    exact ⟨_, mem_image_of_mem _ (vertex hp)⟩
  have hbd (S : Finset (ℚ × ℚ)) : Bornology.IsBounded (rotate '' rationalHull S) :=
    ((rationalHull_compact S).image rotate.continuous_of_finiteDimensional).isBounded
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hne A ha) (hne B hb) (hbd A) (hbd B)
  by_contra! hn
  obtain ⟨e,he,hlt⟩ := exists_between hn
  apply hlt.not_ge
  apply (direct_le ha hb).mpr
  intro x a hx
  obtain ⟨_,⟨b,hb',rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem rotate hx) he hf
  exact ⟨b,hb',sub_le_iff_le_add'.mp ((coord_dist x a b).trans h.le)⟩

theorem metricRat_eq (A B : Finset (ℚ × ℚ)) (ha : A.Nonempty) (hb : B.Nonempty) :
    (metricRat A B ha hb:ℝ) = d₁ (rationalHull A) (rationalHull B) := by
  apply le_antisymm _ (d₁_le_metricRat ha hb)
  rw [metricRat,Rat.cast_max,Rat.cast_zero,Rat.cast_max]
  refine max_le hausdorffDist_nonneg (max_le (direct_le_d₁ ha hb) ?_)
  rw [d₁,hausdorffDist_comm]
  exact direct_le_d₁ hb ha

end ProofAtlas.FPP.Lattice.PolyEval

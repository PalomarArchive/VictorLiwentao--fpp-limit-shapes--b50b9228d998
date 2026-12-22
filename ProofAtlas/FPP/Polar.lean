module

public import ProofAtlas.FPP.Computed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

/-!
# The polar geometry in Section 4

The linear coordinate change (x,y) ↦ (x+y,x-y) realizes the one-norm
isometrically inside the plane with the sup norm. Separation from a
closed one-norm ball converts a support inequality to an actual nearby
point of the approximating polygon.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

def coord (p : Plane) : Plane →ₗ[ℝ] ℝ :=
  p.1 • LinearMap.fst ℝ ℝ ℝ + p.2 • LinearMap.snd ℝ ℝ ℝ

theorem coord_apply (p x : Plane) : coord p x = p.1*x.1 + p.2*x.2 := rfl

theorem coord_comm (p x : Plane) : coord p x = coord x p := by
  rw [coord_apply, coord_apply, mul_comm p.1, mul_comm p.2]

def rotate : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)

theorem rotate_norm (p : Plane) : ‖rotate p‖ = |p.1| + |p.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |p.1+p.2| |p.1-p.2| = _
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem rotate_dist (p q : Plane) :
    dist (rotate p) (rotate q) = |p.1-q.1| + |p.2-q.2| := by
  rw [dist_eq_norm, ← map_sub, rotate_norm]
  rfl

def d₁ (P Q : Set Plane) : ℝ := hausdorffDist (rotate '' P) (rotate '' Q)

private theorem norming_vector (x : Plane) :
    ∃ u : Plane, ‖rotate u‖ = 1 ∧ coord x u = ‖x‖ := by
  let s (a : ℝ) := if 0 ≤ a then (1 : ℝ) else -1
  have hs (a : ℝ) : a * s a = |a| := by
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have ha (a : ℝ) : |s a| = 1 := by unfold s; split <;> simp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with h | h
  · exact ⟨(0,s x.2), by simp [rotate_norm, ha], by simp [coord_apply, hs, max_eq_right h]⟩
  · exact ⟨(s x.1,0), by simp [rotate_norm, ha], by simp [coord_apply, hs, max_eq_left h]⟩

theorem near_of_support {P : Set Plane} (hc : Convex ℝ P) (hk : IsCompact P)
    {q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : Direction, ∃ p ∈ P, coord q x.val ≤ coord p x.val + r) :
    ∃ p ∈ P, dist (rotate q) (rotate p) ≤ r := by
  by_contra hn
  let A := rotate ⁻¹' closedBall (rotate q) r
  have hd : Disjoint P A := Set.disjoint_left.mpr fun p hp ha =>
    hn ⟨p,hp,by rw [dist_comm]; exact ha⟩
  obtain ⟨f, a, b, hlo, hab, hhi⟩ := geometric_hahn_banach_compact_closed hc hk
    ((convex_closedBall _ _).linear_preimage rotate)
    (isClosed_closedBall.preimage rotate.continuous_of_finiteDimensional) hd
  let x : Plane := (f (1,0), f (0,1))
  have hf (u : Plane) : f u = coord x u := by
    rw [coord_comm, coord_apply]
    change f u = u.1 * f (1,0) + u.2 * f (0,1)
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hb : b < f q := hhi q (by simp [hr])
  have hx : 0 < ‖x‖ := by
    by_contra! hzero
    have hx0 := norm_eq_zero.mp (hzero.antisymm (norm_nonneg _))
    obtain ⟨p,hp,_⟩ := h eastDirection
    have ht := (hlo p hp).trans (hab.trans hb)
    simp [hf, hx0, coord_apply] at ht
  let v : Direction := ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']⟩
  obtain ⟨p,hp,hp'⟩ := h v
  have he : ‖x‖ • v.val = x := smul_inv_smul₀ hx.ne' x
  have hscale (u : Plane) : ‖x‖ * coord u v.val = f u := by
    rw [← smul_eq_mul, ← map_smul, he, hf, coord_comm]
  have hqp := mul_le_mul_of_nonneg_left hp' hx.le
  rw [mul_add, hscale, hscale] at hqp
  obtain ⟨u,hu,hux⟩ := norming_vector x
  have hball : q - r • u ∈ A := by
    change dist (rotate (q - r • u)) (rotate q) ≤ r
    rw [map_sub, map_smul, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have hlt := hhi _ hball
  rw [map_sub, map_smul, smul_eq_mul, hf u, hux] at hlt
  linarith [hlo p hp]

/-- The polar of a body written by its defining inequalities. -/
def polarBody (K : Set Plane) : Set Plane := {q | ∀ u ∈ K, coord q u ≤ 1}

def timePolar (ν : normalizedLaws) : Set Plane :=
  {q | ∀ x : Direction, coord q x.val ≤ planeTime ν x.val}

/-- The listed polygon, including the default origin. -/
def polygon (ν : normalizedLaws) (n : ℕ) : Set Plane :=
  convexHull ℝ (insert 0 ((fun q => ((q.1 : ℝ), (q.2 : ℝ))) '' kept ν n))

theorem polygon_compact (ν : normalizedLaws) (n : ℕ) : IsCompact (polygon ν n) :=
  (((kept_finite ν n).image _).insert _).isCompact_convexHull ℝ

theorem polygon_support (ν : normalizedLaws) (n : ℕ) (x : Direction) :
    IsGreatest ((fun p => coord p x.val) '' polygon ν n) (lower ν x n) := by
  refine ⟨?_,?_⟩
  · rcases lower_attained ν x n with he | ⟨q,hq,he⟩
    · exact ⟨0, subset_convexHull ℝ _ (mem_insert _ _), by simp [coord_apply, he]⟩
    · exact ⟨((q.1 : ℝ),(q.2 : ℝ)), subset_convexHull ℝ _
        (mem_insert_of_mem _ (mem_image_of_mem _ hq)), he⟩
  · rintro _ ⟨p,hp,rfl⟩
    change coord p x.val ≤ _
    rw [coord_comm]
    refine convexHull_min ?_ (convex_halfSpace_le (coord x.val).isLinear _) hp
    rintro q (rfl | ⟨r, hr, rfl⟩)
    · simpa [coord_apply] using lower_nonneg ν x n
    · change coord x.val _ ≤ _
      rw [coord_comm]
      exact kept_le_lower _ hr

theorem mem_timePolar_iff {q : Plane} {ν : normalizedLaws} :
    q ∈ timePolar ν ↔ ∀ u : Plane, coord q u ≤ planeTime ν u := by
  refine ⟨fun h u => ?_, fun h x => h x.val⟩
  by_cases hu : u = 0
  · simp [hu, planeTime_zero]
  have hp := norm_pos_iff.mpr hu
  let x : Direction := ⟨‖u‖⁻¹ • u, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  have hx : ‖u‖ • x.val = u := smul_inv_smul₀ hp.ne' u
  rw [← hx, map_smul, planeTime_smul, abs_of_pos hp, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h x) hp.le

private theorem d₁_estimate (K P Q : Set Plane) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : P ⊆ Q) (he : ∀ q ∈ Q, ∃ p ∈ P, dist (rotate q) (rotate p) ≤ r) :
    |d₁ K (c • P) - d₁ K (c • Q)| ≤ c*r := by
  let A := rotate '' (c • P)
  let B := rotate '' (c • Q)
  have hdist : hausdorffEDist A B ≤ ENNReal.ofReal (c*r) := by
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨_, ⟨p,hp,rfl⟩, rfl⟩
      exact ⟨_, ⟨c • p, smul_mem_smul_set (h hp), rfl⟩, by rw [edist_self]; exact bot_le⟩
    · rintro _ ⟨_, ⟨q,hq,rfl⟩, rfl⟩
      obtain ⟨p,hp,hd⟩ := he q hq
      refine ⟨_, ⟨c • p, smul_mem_smul_set hp, rfl⟩, ?_⟩
      rw [edist_dist, map_smul, map_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd hc)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  have hd : hausdorffDist A B ≤ c*r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hc hr))
  have h₁ := hausdorffDist_triangle' (s := rotate '' K) hfin
  have h₂ := hausdorffDist_triangle' (s := rotate '' K) (t := B) (u := A)
    (by rw [hausdorffEDist_comm]; exact hfin)
  rw [hausdorffDist_comm (s := B) (t := A)] at h₂
  change |hausdorffDist _ A - hausdorffDist _ B| ≤ c*r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A bracket on the square gives the geometric error for every comparison
body K. This also works when the polygon is a single point. -/
theorem polygon_error (K : Set Plane) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (π : TableRow k)
    (ν : normalizedLaws) (h : ∀ x : Direction, planeTime π.val x.val ≤ planeTime ν x.val ∧
      planeTime ν x.val ≤ upper π.val x (k+1)) :
    |d₁ K (c • polygon π.val (k+1)) - d₁ K (c • timePolar ν)| ≤ c * errorRat k := by
  rw [errorRat_eq]
  have he : 0 ≤ (eta k : ℝ) :=
    (gap_nonneg _ _ _).trans (gap_le_eta k π eastDirection)
  apply d₁_estimate K _ _ hc he
  · intro p hp x
    have hl : coord p x.val ≤ lower π.val x (k+1) :=
      (polygon_support _ _ _).2 (mem_image_of_mem _ hp)
    exact hl.trans ((lower_le_planeTime _ _ _).trans (h x).1)
  · intro q hq
    refine near_of_support (convex_convexHull ℝ _) (polygon_compact _ _) he fun x => ?_
    obtain ⟨p,hp,heq⟩ := (polygon_support π.val (k+1) x).1
    refine ⟨p,hp,?_⟩
    have hq' := (hq x).trans (h x).2
    change coord p x.val = _ at heq
    linarith [gap_le_eta k π x]

end ProofAtlas.FPP.Lattice

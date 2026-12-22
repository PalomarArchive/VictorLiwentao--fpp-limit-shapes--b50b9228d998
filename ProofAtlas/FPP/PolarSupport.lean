module

public import ProofAtlas.FPP.Polar

/-!
# Support functions and two-sided polar approximation (§4.3)

The seminorm and Hausdorff identities are independent of the probability
model. At the end we apply them to the exact row family and its error.
-/

@[expose] public noncomputable section
open Set Metric
open scoped Pointwise

namespace ProofAtlas.FPP.Lattice

/-- The dual body of a planar seminorm. -/
def seminormPolar (g : Seminorm ℝ Plane) : Set Plane :=
  {p | ∀ x, coord p x ≤ g x}

/-- The support of a planar set in direction x. -/
def supportValue (A : Set Plane) (x : Plane) : ℝ :=
  sSup ((fun p => coord p x) '' A)

/-- Equality of the two polar descriptions also holds in the degenerate case. -/
theorem seminormPolar_eq (g : Seminorm ℝ Plane) :
    seminormPolar g = polarBody {x | g x ≤ 1} := by
  ext p
  refine ⟨fun h x hx => (h x).trans hx, fun h x => ?_⟩
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hr0 := (apply_nonneg g x).trans_lt hr
  have hx : g (r⁻¹ • x) ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0),
      inv_mul_le_iff₀ hr0, mul_one]
    exact hr.le
  have hh := h _ hx
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hr0, mul_one] at hh
  exact hr'.not_ge hh

theorem seminormPolar_zero : seminormPolar (0 : Seminorm ℝ Plane) = {0} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · intro h
    have h' : p.1*p.1 + p.2*p.2 ≤ 0 := h p
    exact Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.1,sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1,sq_nonneg p.2])
  · rintro rfl x
    simp [coord_apply]

theorem seminormPolar_attains (g : Seminorm ℝ Plane) (x : Plane) :
    IsGreatest ((fun p => coord p x) '' seminormPolar g) (g x) := by
  refine ⟨?_,?_⟩
  · by_cases hx : x = 0
    · refine ⟨0,fun y => ?_,?_⟩
      · simp [coord_apply]
      · simp [hx]
    obtain ⟨d, _, hd⟩ := exists_dual_vector'' ℝ x
    change d x = ‖x‖ at hd
    let S := Submodule.span ℝ {x}
    let f : S →ₗ[ℝ] ℝ := (g x / ‖x‖) • d.toLinearMap.comp S.subtype
    have he (u : S) : f u = (g x / ‖x‖) * d u.val := rfl
    have hfx : g x / ‖x‖ * d x = g x := by rw [hd, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    have hle (u : S) : f u ≤ g u.val := by
      rw [he]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
      rw [← ha, map_smul, smul_eq_mul, mul_left_comm, hfx, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)
    obtain ⟨F, hF, hdom⟩ := Module.Dual.exists_extension_of_le_seminorm_real S f hle
    let p : Plane := (F (1,0),F (0,1))
    have hp (y : Plane) : coord p y = F y := by
      rw [coord_comm, coord_apply]
      change y.1 * F (1,0) + y.2 * F (0,1) = F y
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
    refine ⟨p, fun y => by rw [hp]; exact (le_abs_self _).trans (hdom y), ?_⟩
    let u : S := ⟨x, Submodule.subset_span (Set.mem_singleton _)⟩
    change coord p x = _
    rw [hp]
    change F u.val = _
    rw [hF, he]
    exact hfx
  · rintro _ ⟨p,hp,rfl⟩
    exact hp x

theorem seminormPolar_support (g : Seminorm ℝ Plane) (x : Plane) :
    supportValue (seminormPolar g) x = g x :=
  (seminormPolar_attains g x).csSup_eq

theorem timePolar_eq (ν : normalizedLaws) :
    timePolar ν = seminormPolar (timeSeminorm ν) :=
  Set.ext fun _ => mem_timePolar_iff

theorem timePolar_support (ν : normalizedLaws) (x : Plane) :
    supportValue (timePolar ν) x = planeTime ν x := by
  rw [timePolar_eq,seminormPolar_support]
  rfl

section Hausdorff

variable {A B : Set Plane}

theorem supportValue_attains (hA : IsCompact A) (ha : A.Nonempty) (x : Plane) :
    IsGreatest ((fun p => coord p x) '' A) (supportValue A x) := by
  obtain ⟨p,hp,h⟩ := hA.exists_isMaxOn ha (coord x).continuous_of_finiteDimensional.continuousOn
  have hmax : IsGreatest ((fun p => coord p x) '' A) (coord p x) := by
    refine ⟨mem_image_of_mem _ hp, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    change coord q x ≤ _
    rw [coord_comm q, coord_comm p]
    exact h hq
  rw [supportValue, hmax.csSup_eq]
  exact hmax

private theorem dot_le (x : Direction) (a b : Plane) :
    coord a x.val - coord b x.val ≤ dist (rotate a) (rotate b) := by
  have h := x.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hx : |x.val.1| ≤ 1 := (le_max_left ..).trans h.le
  have hy : |x.val.2| ≤ 1 := (le_max_right ..).trans h.le
  have aux {u : ℝ} (hu : |u| ≤ 1) (z : ℝ) : z*u ≤ |z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu)
  rw [coord_apply,coord_apply,rotate_dist]
  linarith only [aux hx (a.1-b.1),aux hy (a.2-b.2)]

private theorem supportValue_sub_le (hA : IsCompact A) (ha : A.Nonempty)
    (hB : IsCompact B) (hb : B.Nonempty) (x : Direction) :
    supportValue A x.val - supportValue B x.val ≤ d₁ A B := by
  obtain ⟨a,ha',he⟩ := (supportValue_attains hA ha x.val).1
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (ha.image rotate) (hb.image rotate)
    ((hA.image rotate.continuous_of_finiteDimensional).isBounded)
    ((hB.image rotate.continuous_of_finiteDimensional).isBounded)
  by_contra! hn
  obtain ⟨_,⟨b,hb',rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem rotate ha') hn hf
  have hb0 := (supportValue_attains hB hb x.val).2 (mem_image_of_mem _ hb')
  change coord a x.val = _ at he
  change coord b x.val ≤ _ at hb0
  exact h.not_ge ((sub_le_sub he.ge hb0).trans (dot_le x a b))

private theorem near_of_supportValue (hA : IsCompact A) (ha : A.Nonempty)
    (hB : IsCompact B) (hb : B.Nonempty) (hcB : Convex ℝ B)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x : Direction, supportValue A x.val - supportValue B x.val ≤ r) :
    ∀ a ∈ rotate '' A, ∃ b ∈ rotate '' B, dist a b ≤ r := by
  rintro _ ⟨a,ha',rfl⟩
  suffices ∃ b ∈ B, dist (rotate a) (rotate b) ≤ r by
    obtain ⟨b,hb',hd⟩ := this
    exact ⟨rotate b,mem_image_of_mem _ hb',hd⟩
  apply near_of_support hcB hB hr
  intro x
  obtain ⟨b,hb',he⟩ := (supportValue_attains hB hb x.val).1
  refine ⟨b,hb',?_⟩
  change coord b x.val = _ at he
  rw [he]
  exact ((supportValue_attains hA ha x.val).2 (mem_image_of_mem _ ha')).trans
    (sub_le_iff_le_add'.mp (h x))

/-- The one-norm Hausdorff distance is the uniform support discrepancy
on the sup-norm unit square. Positive area is unnecessary. -/
theorem d₁_eq_support (hA : IsCompact A) (ha : A.Nonempty) (hcA : Convex ℝ A)
    (hB : IsCompact B) (hb : B.Nonempty) (hcB : Convex ℝ B) :
    d₁ A B = ⨆ x : Direction, |supportValue A x.val - supportValue B x.val| := by
  let f (x : Direction) := |supportValue A x.val - supportValue B x.val|
  have hbound (x : Direction) : f x ≤ d₁ A B := by
    refine abs_sub_le_iff.mpr ⟨supportValue_sub_le hA ha hB hb x, ?_⟩
    rw [d₁,hausdorffDist_comm]
    exact supportValue_sub_le hB hb hA ha x
  have hf : BddAbove (range f) := ⟨d₁ A B, by rintro _ ⟨x,rfl⟩; exact hbound x⟩
  have hr : 0 ≤ ⨆ x, f x := (abs_nonneg _).trans (le_ciSup hf eastDirection)
  let : Nonempty Direction := ⟨eastDirection⟩
  refine le_antisymm (hausdorffDist_le_of_mem_dist hr ?_ ?_) (ciSup_le hbound)
  · exact near_of_supportValue hA ha hB hb hcB hr fun x => (abs_sub_le_iff.mp (le_ciSup hf x)).1
  · exact near_of_supportValue hB hb hA ha hcA hr fun x => (abs_sub_le_iff.mp (le_ciSup hf x)).2

end Hausdorff

theorem seminormPolar_nonempty (g : Seminorm ℝ Plane) : (seminormPolar g).Nonempty :=
  ⟨0,fun x => by simp [coord_apply]⟩

theorem seminormPolar_convex (g : Seminorm ℝ Plane) : Convex ℝ (seminormPolar g) := by
  intro x hx y hy a b ha hb he z
  rw [coord_comm]
  exact convex_halfSpace_le (coord z).isLinear _
    (show coord z x ≤ g z from (coord_comm z x).trans_le (hx z))
    (show coord z y ≤ g z from (coord_comm z y).trans_le (hy z)) ha hb he

theorem seminormPolar_compact (g : Seminorm ℝ Plane) : IsCompact (seminormPolar g) := by
  let r := max (max (g (1,0)) (g (-1,0))) (max (g (0,1)) (g (0,-1)))
  refine (isCompact_closedBall (0:Plane) r).of_isClosed_subset ?_ ?_
  · have he : seminormPolar g = ⋂ z, {x | coord z x ≤ g z} := by
      ext x
      simp only [seminormPolar,mem_iInter,mem_ofPred_eq,coord_comm x]
    rw [he]
    exact isClosed_iInter fun z => isClosed_le (coord z).continuous_of_finiteDimensional
      continuous_const
  intro x hx
  have h₁ := hx (1,0)
  have h₂ := hx (-1,0)
  have h₃ := hx (0,1)
  have h₄ := hx (0,-1)
  simp only [coord_apply,mul_zero,mul_one,mul_neg,add_zero,zero_add] at h₁ h₂ h₃ h₄
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le ((abs_le'.mpr ⟨h₁.trans (le_max_left ..),h₂.trans (le_max_right ..)⟩).trans
    (le_max_left ..)) ((abs_le'.mpr ⟨h₃.trans (le_max_left ..),h₄.trans (le_max_right ..)⟩).trans
    (le_max_right ..))

theorem d₁_seminormPolars (f g : Seminorm ℝ Plane) :
    d₁ (seminormPolar f) (seminormPolar g) = ⨆ x : Direction, |f x.val - g x.val| := by
  rw [d₁_eq_support (seminormPolar_compact f) (seminormPolar_nonempty f) (seminormPolar_convex f)
    (seminormPolar_compact g) (seminormPolar_nonempty g) (seminormPolar_convex g)]
  simp only [seminormPolar_support]

/-- An arbitrary listed polygon and arbitrary normalized law. -/
theorem polygon_distance_eq (k : ℕ) (π : TableRow k) (ν : normalizedLaws) :
    d₁ (polygon π.val (k+1)) (timePolar ν) =
      ⨆ x : Direction, |lower π.val x (k+1) - planeTime ν x.val| := by
  have hn : (polygon π.val (k+1)).Nonempty :=
    ⟨0, subset_convexHull ℝ _ (mem_insert _ _)⟩
  have hs (x : Direction) :
      supportValue (polygon π.val (k+1)) x.val = lower π.val x (k+1) :=
    (polygon_support π.val (k+1) x).csSup_eq
  rw [timePolar_eq, d₁_eq_support (polygon_compact _ _) hn (convex_convexHull ℝ _)
    (seminormPolar_compact _) (seminormPolar_nonempty _) (seminormPolar_convex _)]
  simp only [hs, seminormPolar_support]
  rfl

theorem polygon_inside (k : ℕ) (π : TableRow k) (ν : normalizedLaws)
    (h : ∀ x : Direction, planeTime π.val x.val ≤ planeTime ν x.val ∧
      planeTime ν x.val ≤ upper π.val x (k+1)) :
    polygon π.val (k+1) ⊆ timePolar ν ∧
      d₁ (polygon π.val (k+1)) (timePolar ν) ≤ errorRat k := by
  constructor
  · intro p hp x
    have hl : coord p x.val ≤ lower π.val x (k+1) :=
      (polygon_support _ _ _).2 (mem_image_of_mem _ hp)
    exact hl.trans ((lower_le_planeTime _ _ _).trans (h x).1)
  · let : Nonempty Direction := ⟨eastDirection⟩
    rw [polygon_distance_eq,errorRat_eq]
    apply ciSup_le
    intro x
    rw [abs_of_nonpos (sub_nonpos.mpr ((lower_le_planeTime _ _ _).trans (h x).1)),neg_sub]
    exact (sub_le_sub_right (h x).2 _).trans (gap_le_eta k π x)

/-- Every normalized law admits an inscribed listed polygon of the stated accuracy. -/
theorem exists_polygon_inside (ν : normalizedLaws) (k : ℕ) :
    ∃ π : TableRow k, polygon π.val (k+1) ⊆ timePolar ν ∧
      d₁ (polygon π.val (k+1)) (timePolar ν) ≤ errorRat k := by
  obtain ⟨π,hπ,h⟩ := Rounding.exists_covering_row ν (Nat.succ_pos k)
  exact ⟨⟨π,hπ⟩, polygon_inside k _ ν h⟩

/-- Conversely, the law of each listed row itself witnesses the same accuracy. -/
theorem listed_polygon_inside (k : ℕ) (π : TableRow k) :
    polygon π.val (k+1) ⊆ timePolar π.val ∧
      d₁ (polygon π.val (k+1)) (timePolar π.val) ≤ errorRat k :=
  polygon_inside k π π.val fun _ => ⟨le_rfl,planeTime_le_upper _ _ _⟩

end ProofAtlas.FPP.Lattice

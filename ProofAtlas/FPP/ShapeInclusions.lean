module

public import ProofAtlas.FPP.ShapeScaling

/-!
# Actual random passage balls and deterministic limit shapes

The wet set is thickened by closed half-unit squares. The inner and
outer inclusions characterize the time-constant ball among all compact
sets. Neither convexity nor an interior-point hypothesis is needed.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Set Filter Topology
open scoped Pointwise NNReal ENNReal

/-- The continuum wet region at real time t. -/
def wetRegion (w : Environment) (t : ℝ) : Set Plane :=
  {x | ∃ z : Vertex, travel z w ≤ t ∧ ‖x - point z‖ ≤ 1/2}

/-- The ordinary two shape inclusions, eventually for all real times. -/
def ShapeInclusions (K : Set Plane) (w : Environment) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ t : ℝ in atTop,
    ((1-ε)*t) • K ⊆ wetRegion w t ∧ wetRegion w t ⊆ ((1+ε)*t) • K

theorem exists_near_vertex (x : Plane) : ∃ z : Vertex, ‖x - point z‖ ≤ 1/2 := by
  refine ⟨(round x.1, round x.2), ?_⟩
  simp only [point, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (abs_sub_round _) (abs_sub_round _)

variable {ν : AdmissibleLaw} {w : Environment} {K : Set Plane}

theorem UniformError.cell_bound (h : UniformError (lawTime ν) w) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ (z : Vertex) (x : Plane), ‖x - point z‖ ≤ 1/2 →
      |travel z w - lawTime ν x| ≤ η * ‖x‖ + B := by
  obtain ⟨A,_,hA⟩ := h.affine hη
  let m : ℝ := momentScale ν.val
  have hm : 0 ≤ m := NNReal.coe_nonneg _
  refine ⟨A + η/2 + m*(1458/2), fun z x hx => ?_⟩
  have hr : (radius z : ℝ) ≤ ‖x‖ + 1/2 := by
    rw [← point_norm, ← sub_sub_cancel x (point z)]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hx)
  have hd : |lawTime ν (point z) - lawTime ν x| ≤ m*(1458/2) := by
    rw [lawTime, lawTime, ← mul_sub, abs_mul, abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    refine (planeTime_lipschitz _ _ _).trans ?_
    rw [dist_comm, dist_eq_norm]
    linarith
  refine (abs_sub_le _ (lawTime ν (point z)) _).trans ?_
  linarith [hA z, mul_le_mul_of_nonneg_left hr hη.le]

theorem UniformError.along (h : UniformError (lawTime ν) w) (x : Plane)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ z : Vertex, ‖t • x - point z‖ ≤ 1/2 →
      |travel z w - t * lawTime ν x| ≤ t * η := by
  let δ := η / (‖x‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (‖x‖ + 1) = η := div_mul_cancel₀ _ (by positivity)
  obtain ⟨B,hB⟩ := h.cell_bound hd
  filter_upwards [eventually_ge_atTop (B / δ), eventually_gt_atTop 0] with t ht ht' z hz
  have hu := hB z _ hz
  rw [lawTime_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at hu
  refine hu.trans ?_
  rw [← he]
  linarith [(div_le_iff₀ hd).mp ht]

theorem UniformError.wet_of_lt (h : UniformError (lawTime ν) w)
    {x : Plane} (hx : lawTime ν x < 1) :
    ∀ᶠ t : ℝ in atTop, t • x ∈ wetRegion w t := by
  filter_upwards [h.along x (sub_pos.mpr hx)] with t ht
  obtain ⟨z,hz⟩ := exists_near_vertex (t • x)
  exact ⟨z, by linarith [(abs_le.mp (ht z hz)).2], hz⟩

theorem UniformError.le_of_wet (h : UniformError (lawTime ν) w)
    {x : Plane} (hx : ∀ᶠ t : ℝ in atTop, t • x ∈ wetRegion w t) :
    lawTime ν x ≤ 1 := by
  by_contra! he
  obtain ⟨t, ht, ht', z, hz, hz'⟩ := ((h.along x
      (show 0 < (lawTime ν x-1)/2 by linarith)).and ((eventually_gt_atTop 0).and hx)).exists
  linarith [(abs_le.mp (ht z hz')).1, mul_lt_mul_of_pos_left he ht']

/-- A closed candidate giving the inclusions must be exactly the unit
ball, even without a priori boundedness of that ball. -/
theorem UniformError.eq_of_inclusions (h : UniformError (lawTime ν) w)
    (hk : IsClosed K) (hi : ShapeInclusions K w) : limitShape ν = K := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := (nhdsGT_basis (0:ℝ)).mem_of_mem zero_lt_one
  apply Subset.antisymm
  · intro x hx
    have hl : Tendsto (fun ε : ℝ => (1+ε)⁻¹ • (1-ε) • x) (𝓝[>] 0) (𝓝 x) := by
      simpa using ((ht.const_add 1).inv₀ (by norm_num)).smul
        ((ht.const_sub 1).smul (tendsto_const_nhds (x := x)))
    apply hk.mem_of_tendsto hl
    filter_upwards [hp] with ε hε
    have hlt : lawTime ν ((1-ε) • x) < 1 := by
      rw [lawTime_smul, abs_of_pos (sub_pos.mpr hε.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hε.2.le) (show lawTime ν x ≤ 1 from hx)).trans_lt
        (sub_lt_self _ hε.1)
    obtain ⟨t, hwet, ht', ht''⟩ := ((h.wet_of_lt hlt).and
      ((hi ε hε.1 hε.2).and (eventually_gt_atTop 0))).exists
    have he := ht'.2 hwet
    rw [mul_comm (1+ε), mul_smul, mem_smul_set_iff_inv_smul_mem₀ ht''.ne',
      inv_smul_smul₀ ht''.ne', mem_smul_set_iff_inv_smul_mem₀ (by linarith [hε.1] : 1+ε ≠ 0)] at he
    exact he
  · intro x hx
    have hl : Tendsto (fun ε : ℝ => (1-ε) • x) (𝓝[>] 0) (𝓝 x) := by
      simpa using (ht.const_sub 1).smul (tendsto_const_nhds (x := x))
    apply le_of_tendsto (((lawTime_continuous ν).tendsto x).comp hl)
    filter_upwards [hp] with ε hε
    apply h.le_of_wet
    filter_upwards [hi ε hε.1 hε.2] with t ht'
    rw [← mul_smul, mul_comm]
    exact ht'.1 (smul_mem_smul_set hx)

theorem lawTime_coercive_of_compact (hk : IsCompact (limitShape ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, c * ‖x‖ ≤ lawTime ν x := by
  rcases planeTime_dichotomy (unitLaw ν) with h | ⟨c,hc,h⟩
  · obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0 : Plane)
    have hx : (r+1,0) ∈ limitShape ν := by
      change lawTime ν (r+1,0) ≤ 1
      rw [lawTime, h, mul_zero]
      exact zero_le_one
    have hh := Metric.mem_closedBall.mp (hr hx)
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hh
    linarith [le_abs_self (r+1)]
  · have hp := NNReal.coe_pos.mpr (momentScale_pos ν.property.1
      (ν.property.2.trans_le bondThreshold_le_one))
    exact ⟨_, mul_pos hp hc, fun x => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x) hp.le⟩

theorem mem_scaled_limitShape {t : ℝ} (ht : 0 < t) (x : Plane) :
    x ∈ t • limitShape ν ↔ lawTime ν x ≤ t := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change lawTime ν (t⁻¹ • x) ≤ 1 ↔ _
  rw [lawTime_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]

/-- Inclusions in both directions for any model whose time constant
has a positive lower bound on the unit sphere. -/
theorem UniformError.shape_of_coercive (h : UniformError (lawTime ν) w)
    {c : ℝ} (hc : 0 < c) (hg : ∀ x : Plane, c * ‖x‖ ≤ lawTime ν x) :
    ShapeInclusions (limitShape ν) w := by
  intro ε hε he
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨B,hB⟩ := h.cell_bound (mul_pos hδ hc)
  filter_upwards [eventually_ge_atTop (B / (ε/4)), eventually_gt_atTop 0] with t ht hp
  have hcell (z : Vertex) (x : Plane) (hx : ‖x - point z‖ ≤ 1/2) :
      |travel z w - lawTime ν x| ≤ (ε/4) * lawTime ν x + t * (ε/4) := by
    refine (hB z x hx).trans (add_le_add ?_ ((div_le_iff₀ hδ).mp ht))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg x) hδ.le
  constructor
  · intro x hx
    obtain ⟨z,hz⟩ := exists_near_vertex x
    have hu := (mem_scaled_limitShape (mul_pos (sub_pos.mpr he) hp) x).mp hx
    have hu' : lawTime ν x ≤ t := hu.trans (mul_le_of_le_one_left hp.le (by linarith))
    refine ⟨z, ?_, hz⟩
    linarith [(abs_le.mp (hcell z x hz)).2, mul_le_mul_of_nonneg_left hu' hδ.le, mul_pos hε hp]
  · rintro x ⟨z,hz,hx⟩
    apply (mem_scaled_limitShape (show 0 < (1+ε)*t by positivity) _).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε/4 by linarith)
    calc
      _ ≤ t + t*(ε/4) := by linarith [(abs_le.mp (hcell z x hx)).1]
      _ ≤ _ := by
        have hl : 1 + ε/4 ≤ (1-ε/4)*(1+ε) := by nlinarith
        linarith [mul_le_mul_of_nonneg_right hl hp.le]

theorem NormalizedLimit.ae_shape_iff (h : NormalizedLimit) (ν : AdmissibleLaw)
    {K : Set Plane} (hk : IsCompact K) :
    ∀ᵐ w ∂field ν.val, ShapeInclusions K w ↔ limitShape ν = K := by
  filter_upwards [h.ae_lawTime ν] with w hw
  refine ⟨hw.eq_of_inclusions hk.isClosed, ?_⟩
  rintro rfl
  obtain ⟨_,hc,hg⟩ := lawTime_coercive_of_compact hk
  exact hw.shape_of_coercive hc hg

theorem NormalizedLimit.shape_iff (h : NormalizedLimit) (ν : AdmissibleLaw)
    {K : Set Plane} (hk : IsCompact K) :
    (∀ᵐ w ∂field ν.val, ShapeInclusions K w) ↔ limitShape ν = K := by
  constructor
  · intro ha
    obtain ⟨w, hw, hw'⟩ := (ha.and (h.ae_shape_iff ν hk)).exists
    exact hw'.mp hw
  · exact fun he => (h.ae_shape_iff ν hk).mono fun _ hw => hw.mpr he

theorem NormalizedLimit.excludes_noninterior (h : NormalizedLimit) (ν : AdmissibleLaw)
    (hk : IsCompact K) (ho : (0 : Plane) ∉ interior K) :
    ∀ᵐ w ∂field ν.val, ¬ ShapeInclusions K w := by
  filter_upwards [h.ae_shape_iff ν hk] with w hw
  exact fun hs => ho ((hw.mp hs) ▸ zero_interior_limitShape ν)

end ProofAtlas.FPP.Lattice

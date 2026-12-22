module

public import ProofAtlas.FPP.Dimension
public import ProofAtlas.FPP.Constant
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Compact families of finite observations (§8.2)

A law concentrated on k locations can be tracked jointly with this list
of locations. The incidence relation is closed for weak convergence,
including collisions and the loss of atoms. The resulting compact image
includes the zero profile of every degenerate law.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

variable {k d : ℕ} {ν : ProbabilityMeasure ℝ≥0}

/-- Joint parameter space for k possibly repeated locations in [0,1]
and a normalized law. -/
abbrev Atoms.Params (k : ℕ) := (Fin k → Iic (1:ℝ≥0)) × normalizedLaws

namespace Atoms

def incidence (k : ℕ) : Set (Params k) :=
  {p | ∀ᵐ t ∂p.2.val.toMeasure, ∃ i, t = (p.1 i).val}

theorem incidence_closed (k : ℕ) : IsClosed (incidence k) := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  have hμ : Tendsto (fun q : Params k => q.2.val) (𝓝 p) (𝓝 p.2.val) :=
    (continuous_subtype_val.comp continuous_snd).tendsto p
  have hs : ∀ᵐ t ∂p.2.val.toMeasure, t ∈ p.2.val.toMeasure.support := Measure.support_mem_ae
  refine hs.mono fun t ht => ?_
  by_contra! h
  choose U V hU hV htu hv hd using fun i => t2_separation (h i)
  have hO := isOpen_iInter_of_finite hU
  have hpos := (Measure.mem_support_iff_forall t).mp ht _ (hO.mem_nhds (mem_iInter.mpr htu))
  have hm := eventually_lt_of_lt_liminf (hpos.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hO))
  have hnear : ∀ᶠ q : Params k in 𝓝 p, ∀ i, (q.1 i).val ∈ V i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun q : Params k => (q.1 i).val) := by fun_prop
    exact (hc.tendsto p).eventually ((hV i).mem_nhds (hv i))
  obtain ⟨q,hq,hqm,hqv⟩ := (hp.and_eventually (hm.and hnear)).exists
  apply hqm.ne'
  refine measure_mono_null ?_ (ae_iff.mp hq)
  rintro t' ht' ⟨i,rfl⟩
  exact disjoint_left.mp (hd i) (mem_iInter.mp ht' i) (hqv i)

theorem incidence_compact (k : ℕ) : IsCompact (incidence k) := by
  let : CompactSpace (Iic (1:ℝ≥0)) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a:=(⊥:ℝ≥0)) (b:=1)))
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  exact (incidence_closed k).isCompact

theorem incidence_iff (ρ : normalizedLaws) :
    (∃ y, (y,ρ) ∈ incidence k) ↔
      FewAtoms ρ.val k ∧ ∀ᵐ t ∂ρ.val.toMeasure, t ≤ 1 := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    change ∀ᵐ t ∂ρ.val.toMeasure, ∃ i, t = (y i).val at hy
    let S := Finset.univ.image (fun i => (y i).val)
    refine ⟨⟨S,Finset.card_image_le.trans_eq (by simp),?_⟩,?_⟩
    · apply mem_ae_iff.mp
      filter_upwards [hy] with t ht
      obtain ⟨i,rfl⟩ := ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    filter_upwards [hy] with t ht
    obtain ⟨i,rfl⟩ := ht
    exact (y i).property
  rintro ⟨⟨S,hs,hμ⟩,hb⟩
  let e : S ↪ Fin k := S.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
  let g : S → Iic (1:ℝ≥0) := fun t => ⟨min t.val 1, min_le_right _ _⟩
  let f : Fin k → Iic (1:ℝ≥0) := Function.extend e g (fun _ => (⟨1,le_rfl⟩ : Iic (1:ℝ≥0)))
  refine ⟨f, ?_⟩
  have hS : ∀ᵐ t ∂ρ.val.toMeasure, t ∈ S := mem_ae_iff.mpr hμ
  change ∀ᵐ t ∂ρ.val.toMeasure, ∃ i, t = (f i).val
  filter_upwards [hS,hb] with t ht ht'
  refine ⟨e ⟨t,ht⟩,?_⟩
  unfold f
  rw [e.injective.extend_apply g _ ⟨t,ht⟩]
  exact (min_eq_left ht').symm

theorem planeTime_continuous_law (x : Plane) :
    Continuous (fun ρ : normalizedLaws => planeTime ρ x) := by
  by_cases hx : x = 0
  · simp [hx, planeTime_zero, continuous_const]
  have hp := norm_pos_iff.mpr hx
  let y : Direction := ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  have ht : Continuous (fun ρ : normalizedLaws => (ρ,y)) := continuous_id.prodMk continuous_const
  have hxy : x = ‖x‖ • y.val := (smul_inv_smul₀ hp.ne' x).symm
  rw [hxy]
  simp_rw [planeTime_smul]
  exact (profile_continuous.comp ht).const_mul _

end Atoms

theorem FewAtoms.scale (hν : FewAtoms ν k) (c : ℝ≥0) : FewAtoms (scale ν c) k := by
  obtain ⟨S,hs,hm⟩ := hν
  let T := S.image (fun x => c * x)
  refine ⟨T,Finset.card_image_le.trans hs,?_⟩
  rw [← (scale_law _ _).measure_preimage T.measurableSet.compl.nullMeasurableSet]
  refine measure_mono_null ?_ hm
  intro t ht h
  exact ht (Finset.mem_image_of_mem _ h)

theorem ae_scale_le {M : ℝ≥0} (h : ∀ᵐ t ∂ν.toMeasure, t ≤ M) (c : ℝ≥0) :
    ∀ᵐ t ∂(scale ν c).toMeasure, t ≤ c*M := by
  rw [← (scale_law _ _).map_eq, ae_map_iff (scale_law ν c).measurable.aemeasurable
    measurableSet_Iic]
  exact h.mono fun _ ht => mul_le_mul_right ht _

/-- The compact data to avoid. Positions are bounded by M, and degenerate
laws contribute the zero profile. -/
def boundedData (k : ℕ) (M : ℝ≥0) (X : Fin d → Plane) : Set (Fin d → ℝ) :=
  {z | ∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧ (∀ᵐ t ∂ν.val.toMeasure, t ≤ M) ∧
    z = fun i => gauge (limitShape ν) (X i)} ∪ {0}

theorem boundedData_subset (k : ℕ) (M : ℝ≥0) (X : Fin d → Plane) :
    boundedData k M X ⊆ observations k X ∪ {0} := by
  rintro _ (⟨ν,hν,_,rfl⟩|h)
  · exact Or.inl ⟨_,hν,rfl⟩
  · exact Or.inr h

theorem boundedData_eq (k : ℕ) {M : ℝ≥0} (hM : 0 < M) (X : Fin d → Plane) :
    boundedData k M X =
      (fun p : Atoms.Params k => fun i => (M:ℝ) * planeTime p.2 (X i)) '' Atoms.incidence k ∪
        {0} := by
  ext z
  constructor
  · rintro (⟨ν,hν,hb,rfl⟩|hz)
    case inr => exact Or.inr hz
    left
    have h1 := ae_scale_le hb M⁻¹
    rw [inv_mul_cancel₀ hM.ne'] at h1
    let ρ : normalizedLaws := ⟨scale ν.val M⁻¹, (momentSq_bounded h1).trans_eq (by simp)⟩
    obtain ⟨y,hy⟩ := (Atoms.incidence_iff ρ).mpr ⟨hν.scale _,h1⟩
    refine ⟨(y,ρ),hy,funext fun i => ?_⟩
    rw [gauge_limitShape, lawTime_scaled ν ρ hM (by
      dsimp [ρ]
      rw [scale_scale, mul_inv_cancel₀ hM.ne', scale_one])]
  rintro (⟨⟨y,ρ⟩,hp,rfl⟩|hz)
  case inr => exact Or.inr hz
  obtain ⟨hf,hb⟩ := (Atoms.incidence_iff ρ).mp ⟨_,hp⟩
  by_cases hν : ρ.val {0} < bondThreshold
  · left
    let ν : AdmissibleLaw := ⟨scale ρ.val M, scale_momentSq_finite ρ M,
      (scale_zero_mass _ hM).trans_lt hν⟩
    have hb' := ae_scale_le hb M
    rw [mul_one] at hb'
    refine ⟨ν,hf.scale _,hb',funext fun i => ?_⟩
    rw [gauge_limitShape, lawTime_scaled ν ρ hM rfl]
  · right
    apply mem_singleton_iff.mpr
    ext i
    simp [planeTime_eq_zero_of_supercritical ρ (not_lt.mp hν)]

theorem boundedData_compact (k : ℕ) {M : ℝ≥0} (hM : 0 < M) (X : Fin d → Plane) :
    IsCompact (boundedData k M X) := by
  rw [boundedData_eq _ hM]
  refine IsCompact.union ((Atoms.incidence_compact _).image ?_) isCompact_singleton
  apply continuous_pi
  intro i
  exact ((Atoms.planeTime_continuous_law (X i)).comp continuous_snd).const_mul _

theorem boundedData_dimH_lt (hk : 2*k-1 < d) (M : ℝ≥0) (X : Fin d → Plane) :
    dimH (boundedData k M X) < d :=
  (dimH_mono (boundedData_subset k M X)).trans_lt (dimH_observations_zero_lt hk X)

theorem dense_compl_boundedData (hk : 2*k-1 < d) (M : ℝ≥0) (X : Fin d → Plane) :
    Dense (boundedData k M X)ᶜ :=
  (dense_compl_observations_zero hk X).mono (compl_subset_compl.mpr (boundedData_subset _ _ _))

/-- Every nonempty open target set contains a closed box of positive
side lengths disjoint from all the bounded finite observations. -/
theorem boundedData_avoid_box (hk : 2*k-1 < d) {M : ℝ≥0} (hM : 0 < M) (X : Fin d → Plane)
    {U : Set (Fin d → ℝ)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧
      (Set.pi univ fun i => Icc (a i) (b i)) ⊆ U ∩ (boundedData k M X)ᶜ := by
  obtain ⟨z,hz⟩ := (dense_compl_boundedData hk M X).inter_open_nonempty U ho hu
  have h := (ho.inter (boundedData_compact k hM X).isClosed.isOpen_compl).mem_nhds hz
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨fun i => z i - r, fun i => z i + r, fun i => by linarith, ?_⟩
  simpa only [closedBall_pi z hr.le, Real.closedBall_eq_Icc] using hh

/-- A competitor with finite support is captured at all sufficiently large
stages, even if its support and the observations are unknown in advance. -/
theorem FewAtoms.eventually_bounded {ν : AdmissibleLaw} (hf : FewAtoms ν.val k) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (X : Fin m → Plane),
      (fun i => gauge (limitShape ν) (X i)) ∈ boundedData n n X := by
  obtain ⟨S,hS,hμ⟩ := hf
  have hae : ∀ᵐ t ∂ν.val.toMeasure, t ∈ S := mem_ae_iff.mpr hμ
  filter_upwards [eventually_ge_atTop k,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (S.sup id))] with n hn hn'
  intro m X
  refine Or.inl ⟨ν,⟨S,hS.trans hn,hμ⟩,?_,rfl⟩
  exact hae.mono fun _ ht => (Finset.le_sup (f:=id) ht).trans hn'

/-- The obstruction used at the end of both constructions of §8. A
sequence of separating blocks rules out *every* finite competitor. -/
theorem no_finite_competitor {K : Set Plane}
    (h : ∃ᶠ n : ℕ in atTop, ∃ (m : ℕ) (X : Fin m → Plane),
      (fun i => gauge K (X i)) ∉ boundedData n n X) :
    ∀ (ν : AdmissibleLaw) (k : ℕ), FewAtoms ν.val k → limitShape ν ≠ K := by
  rintro ν k hf rfl
  obtain ⟨n,⟨m,X,hX⟩,hn⟩ := (h.and_eventually hf.eventually_bounded).exists
  exact hX (hn m X)

end ProofAtlas.FPP.Lattice

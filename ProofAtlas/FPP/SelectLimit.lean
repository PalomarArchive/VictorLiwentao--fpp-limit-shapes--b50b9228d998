module

public import ProofAtlas.FPP.SelectRow
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weak limits of the deterministically selected laws (§5.1)
Track the minimizing scale and normalized row together in one compact
set. Product continuity identifies the limit of the *scaled laws*
themselves. The resulting law has the prescribed body and achieves the
optimal four-sample moment.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {K : Set Plane}

namespace Selection

def scaled (p : ℝ × normalizedLaws) := scale p.2.val p.1.toNNReal

theorem scaled_continuous : Continuous scaled := by
  let A := fun p : ℝ × normalizedLaws => (diracProba p.1.toNNReal, p.2.val)
  have hA : Continuous A := (continuous_diracProba.comp
    (continuous_real_toNNReal.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd)
  let mul := fun p : ℝ≥0 × ℝ≥0 => p.1*p.2
  have hm : Continuous mul := continuous_fst.mul continuous_snd
  have hf := (ProbabilityMeasure.continuous_map hm).comp
    (ProbabilityMeasure.continuous_prod.comp hA)
  refine hf.congr fun p => ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.dirac p.1.toNNReal).prod p.2.val.toMeasure).map mul = _
  rw [Measure.dirac_prod,Measure.map_map hm.measurable measurable_prodMk_left]
  rfl

def compactDomain (K : Set Plane) : Set (ℝ × normalizedLaws) :=
  Icc 0 (sSup (range (phi K))) ×ˢ univ

theorem domain_compact (K : Set Plane) : IsCompact (compactDomain K) := by
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  exact isCompact_Icc.prod isCompact_univ

theorem pair_mem (hb : BddAbove (range (phi K))) (k : ℕ) :
    (factor K k,(row K k).val) ∈ compactDomain K :=
  ⟨⟨(factor_bounds K k).1,(factor_bounds K k).2.trans (le_csSup hb (mem_range_self k))⟩,
    mem_univ _⟩

theorem profile_limit (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {a : ℝ} {ρ : normalizedLaws}
    (ht : Tendsto (fun i => (factor K (l i),(row K (l i)).val)) atTop (𝓝 (a,ρ))) :
    ∀ x : Direction, radial K x = a * profile ρ x := by
  have ha : Tendsto (fun i => factor K (l i)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp ht
  have hr : Tendsto (fun i => (row K (l i)).val) atTop (𝓝 ρ) := (continuous_snd.tendsto _).comp ht
  have hφ := (radial_attainment hk hc ho hb).2.comp hl
  have hn : Tendsto (fun i => (↑(l i+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hl)
  have hu := ((hφ.sub ha).div_atTop hn).add (ha.mul (eta_tendsto.comp hl))
  rw [mul_zero,add_zero] at hu
  intro x
  obtain ⟨v,hv⟩ := table_covers.grid x
  have hx := hv.comp hl
  have hl' := ((((continuous_reciprocal_radius hk hc ho).tendsto x).comp hx).sub
    (ha.mul ((profile_continuous.tendsto (ρ,x)).comp (hr.prodMk_nhds hx)))).abs
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto' hl' hu (fun i => approach K (l i) (v (l i)))

theorem optimal_scaled (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) {a : ℝ} {ρ : normalizedLaws}
    (ha : (a,ρ) ∈ compactDomain K) (he : ∀ x, radial K x = a * profile ρ x) :
    ∃ ν : AdmissibleLaw, limitShape ν = K ∧
      (momentScale ν.val:ℝ) = sInf (realizingMoments K) ∧ scaled (a,ρ) = ν.val := by
  have ha₀ : 0 ≤ a := ha.1.1
  have hh : 0 < a * profile ρ eastDirection :=
    (he eastDirection) ▸ (show 0 < radial K eastDirection from reciprocal_radius_pos hk hc ho _)
  have ha' : 0 < a := lt_of_le_of_ne ha₀ (fun h => by simp [← h] at hh)
  have hp : 0 < timeConstant ρ east := by
    rw [← planeTime_point]
    simpa [profile, eastDirection, point, east] using pos_of_mul_pos_right hh ha₀
  have hpos : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha'
  let ν : AdmissibleLaw := ⟨scaled (a,ρ),scale_momentSq_finite ρ _, by
    change scale ρ.val a.toNNReal {0} < _
    rw [scale_zero_mass _ hpos]
    exact subcritical_of_positive ρ hp⟩
  have hν : limitShape ν = K := by
    apply (limitShape_iff_radial hk hc ho ν).mpr
    intro x
    rw [he, lawTime_scaled ν ρ hpos rfl, Real.coe_toNNReal _ ha₀]
    rfl
  have hm : (momentScale ν.val:ℝ) ≤ a :=
    (NNReal.coe_le_coe.mpr (scale_momentScale_le ρ a.toNNReal)).trans_eq
      (Real.coe_toNNReal _ ha₀)
  refine ⟨ν,hν,?_,rfl⟩
  rw [← radial_sup_eq_inf hk hc ho hb]
  exact (hm.trans ha.1.2).antisymm ((radial_attainment hk hc ho hb).1.2 ⟨ν,hν,rfl⟩)

end Selection

open Selection

theorem selectedLaw_tight (hb : BddAbove (range (phi K))) :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) | μ ∈ range (selectedLaw K)} := by
  apply isTightMeasureSet_of_isCompact_closure
  have h := (domain_compact K).image scaled_continuous
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨k,rfl⟩
  exact ⟨_,pair_mem hb k,rfl⟩

/-- Every subsequence has a further subsequence converging weakly to
an admissible realizing law of minimum moment scale. -/
theorem selectedLaw_optimal (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ν : AdmissibleLaw, limitShape ν = K ∧ (momentScale ν.val:ℝ) = sInf (realizingMoments K) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (selectedLaw K ∘ φ ∘ ψ) atTop (𝓝 ν.val) := by
  obtain ⟨⟨a,ρ⟩,ha,ψ,hψ,ht⟩ := (domain_compact K).tendsto_subseq
    (x := fun i => (factor K (φ i),(row K (φ i)).val)) (fun _ => pair_mem hb _)
  have he := profile_limit hk hc ho hb (hφ.tendsto_atTop.comp hψ.tendsto_atTop) ht
  obtain ⟨ν,hν,hm,hv⟩ := optimal_scaled hk hc ho hb ha he
  refine ⟨ν,hν,hm,ψ,hψ,?_⟩
  rw [← hv]
  exact (scaled_continuous.tendsto _).comp ht

end ProofAtlas.FPP.Lattice

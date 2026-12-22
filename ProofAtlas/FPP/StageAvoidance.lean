module

public import ProofAtlas.FPP.StageLimit

/-!
# The diagonal shape has no finite-law realization

Even a finite competitor with supercritical mass at zero is excluded.
In that case the outer inclusion fails on a single coordinate ray.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Pointwise
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

def law : AdmissibleLaw := edgeLaw F
def body : Set Plane := limitShape law

theorem law_rational : ∀ᵐ t ∂law.val.toMeasure,
    t ∈ Icc (1:ℝ≥0) 2 ∧ ∃ q : ℚ, (q:ℝ) = t := by
  have hr : MeasurableSet {x : ℝ≥0 | ∃ q : ℚ, (q:ℝ) = x} :=
    measurable_subtype_coe (Set.countable_range (fun q : ℚ => (q:ℝ))).measurableSet
  rw [law,← F_bounded.law.map_eq,
    ae_map_iff F_bounded.meas.real_toNNReal.aemeasurable
      (p := fun t => t ∈ Icc (1:ℝ≥0) 2 ∧ ∃ q : ℚ, (q:ℝ) = t)
      (measurableSet_Icc.inter hr)]
  refine ae_of_all _ fun t => ?_
  obtain ⟨q,_,he⟩ := X_mem (stage (f_stabilizes t).choose).code t
  rw [mem_Icc,← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (F_bounded.nonneg _)]
  exact ⟨F_range t,q,he.symm⟩

theorem body_compact : IsCompact body := limitShape_compact law

theorem body_limit : ∀ᵐ w ∂field law.val, ShapeInclusions body w :=
  (normalized_limit.shape_iff law body_compact).mpr rfl

theorem outside (n : ℕ) :
    ∃ Y : Fin (2*(n+1)) → Plane,
      (fun i => gauge body (Y i)) ∉ boundedData (n+1) ↑(n+1:ℕ) Y := by
  obtain ⟨_,_,_,_,Y,hy,hd⟩ := step n
  refine ⟨Atoms.castPoint ∘ Y,fun hm => ?_⟩
  have h := hd _ hm
  simp only [Function.comp_apply,body,law,gauge_limitShape,Rat.cast_mul,Rat.cast_ofNat] at h
  have hp := b_pos (n+1)
  have hu := profile_close F_bounded (X_bounded (stage (n+1)).ok)
    (fun t _ => (F_range t).2) (fun t _ => (f_bound _ t).2)
    (by positivity : 0 ≤ 2*b (n+1)) (fun t _ => uniform (n+1) t) hy
  rw [dist_comm] at h
  have hv := h.trans hu
  change 16*b (n+1) ≤ 4*(2*b (n+1)) at hv
  linarith

theorem avoidance : ∀ (ν : AdmissibleLaw) (k : ℕ), FewAtoms ν.val k → limitShape ν ≠ body := by
  apply no_finite_competitor
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨Y,hY⟩ := outside n
    exact ⟨_,Y,by simpa using hY⟩

theorem supercritical_failure {ν : ProbabilityMeasure ℝ≥0} {M : ℝ≥0}
    (hM : 0 < M) (hb : ∀ᵐ x ∂ν.toMeasure, x ≤ M) (hν : bondThreshold ≤ ν {0}) :
    ∀ᵐ w ∂field ν, ¬ShapeInclusions body w := by
  have h1 := ae_scale_le hb M⁻¹
  rw [inv_mul_cancel₀ hM.ne'] at h1
  let ρ : normalizedLaws := ⟨scale ν M⁻¹,(momentSq_bounded h1).trans_eq (by simp)⟩
  have hρ : bondThreshold ≤ ρ.val {0} := hν.trans_eq (scale_zero_mass ν (inv_pos.mpr hM)).symm
  have hz := planeTime_eq_zero_of_supercritical ρ hρ
  have hm : Measurable (fun x : ℝ≥0 => M⁻¹ * x) := by fun_prop
  have hs : MeasurePreserving (fun w : Environment => fun i => M⁻¹ * w i)
      (field ν) (field ρ.val) :=
    ⟨measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i),
      (field_law hm (scale_law ν M⁻¹).hasLaw).map_eq⟩
  filter_upwards [hs.quasiMeasurePreserving.ae (normalized_limit.ae_uniformError ρ)] with w hw
  intro h
  have hp : 0 < (M:ℝ) := NNReal.coe_pos.mpr hM
  have hh := hw ((M:ℝ)⁻¹/4) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  obtain ⟨n,hn,hu,hx⟩ := ((eventually_gt_atTop 0).and (hh.and
    (ht.eventually (h (1/2) (by norm_num) (by norm_num))))).exists
  let z : Vertex := (n,0)
  have hr : Lattice.radius z = n := by simp [z,Lattice.radius]
  have ht' : travel z w ≤ (n:ℝ)/4 := by
    have hl := hu z hr.ge
    rw [hr,hz,sub_zero] at hl
    unfold travel at hl ⊢
    rw [passageTime_scale (inv_pos.mpr hM),NNReal.coe_mul,NNReal.coe_inv] at hl
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
    exact ((le_abs_self _).trans hl).trans_eq (by ring)
  have hm' : point z ∈ wetRegion w ((n:ℝ)/4) := ⟨z,ht',by simp⟩
  obtain ⟨x,hx',he⟩ := hx.2 hm'
  have hnorm : ‖x‖ ≤ 1 := (F_bounded.norm_le x).trans hx'
  have heq := congrArg (fun a : Plane => ‖a‖) he
  dsimp only at heq
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),point_norm,hr] at heq
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  nlinarith

/-- No finitely supported probability law gives the required inclusions
even on an event of positive probability. -/
theorem all_finite_fail (ν : ProbabilityMeasure ℝ≥0) (k : ℕ) (hf : FewAtoms ν k) :
    ∀ᵐ w ∂field ν, ¬ShapeInclusions body w := by
  obtain ⟨S,hs,hμ⟩ := hf
  let M := S.sup id + 1
  have hM : 0 < M := by unfold M; positivity
  have ha : ∀ᵐ t ∂ν.toMeasure, t ∈ S := mem_ae_iff.mpr hμ
  have hb : ∀ᵐ t ∂ν.toMeasure, t ≤ M := ha.mono fun t ht =>
    (Finset.le_sup (f := id) ht).trans (le_add_of_nonneg_right zero_le)
  rcases lt_or_ge (ν {0}) bondThreshold with hν | hν
  · let μ : AdmissibleLaw := ⟨ν,ne_top_of_le_ne_top ENNReal.coe_ne_top (momentSq_bounded hb),hν⟩
    filter_upwards [normalized_limit.ae_shape_iff μ body_compact] with w hw
    exact fun h => avoidance μ k ⟨S,hs,hμ⟩ (hw.mp h)
  exact supercritical_failure hM hb hν

end ProofAtlas.FPP.Exclusion

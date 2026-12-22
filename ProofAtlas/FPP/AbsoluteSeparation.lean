module

public import ProofAtlas.FPP.PrefixSeparation

/-!
# Finite-law exclusion also for arbitrary finitely supported competitors

The compact set need not have a specified inradius or circumradius.
A bounded edge law at or above the percolation threshold at zero
violates the outer inclusion along the first coordinate ray.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Pointwise
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

theorem compact_exclusion {K : Set Plane} (hK : IsCompact K)
    {ν : ProbabilityMeasure ℝ≥0} {M : ℝ≥0} (hM : 0 < M)
    (hb : ∀ᵐ t ∂ν.toMeasure, t ≤ M) (hc : bondThreshold ≤ ν {0}) :
    ∀ᵐ w ∂field ν, ¬ShapeInclusions K w := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  let D := 2*(|R|+1)
  have hd : 0 < D := by unfold D; positivity
  have hd' : (1+1/2)*R < D := by unfold D; linarith [le_abs_self R,abs_nonneg R]
  have hu := ae_scale_le hb M⁻¹
  rw [inv_mul_cancel₀ hM.ne'] at hu
  let ρ : normalizedLaws := ⟨scale ν M⁻¹,(momentSq_bounded hu).trans_eq (by simp)⟩
  have hρ : bondThreshold ≤ ρ.val {0} := hc.trans_eq (scale_zero_mass ν (inv_pos.mpr hM)).symm
  have hz := planeTime_eq_zero_of_supercritical ρ hρ
  have hm : Measurable (fun t : ℝ≥0 ↦ M⁻¹*t) := by fun_prop
  have hs : MeasurePreserving (fun w : Environment ↦ fun i ↦ M⁻¹ * w i)
      (field ν) (field ρ.val) :=
    ⟨measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i),
      (field_law hm (scale_law ν M⁻¹).hasLaw).map_eq⟩
  filter_upwards [hs.quasiMeasurePreserving.ae (normalized_limit.ae_uniformError ρ)] with w hw
  intro h
  have hp := NNReal.coe_pos.mpr hM
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)/D) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hd
  have hh := hw ((M:ℝ)⁻¹/D) (by positivity)
  obtain ⟨n,hn,ha,hx⟩ := ((eventually_gt_atTop 0).and (hh.and
    (ht.eventually (h (1/2) (by norm_num) (by norm_num))))).exists
  let z : Vertex := (n,0)
  have hr : Lattice.radius z = n := by simp [z,Lattice.radius]
  have ht' : travel z w ≤ (n:ℝ)/D := by
    have hl := ha z hr.ge
    rw [hr,hz,sub_zero] at hl
    unfold travel at hl ⊢
    rw [passageTime_scale (inv_pos.mpr hM),NNReal.coe_mul,NNReal.coe_inv] at hl
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
    exact ((le_abs_self _).trans hl).trans_eq (by ring)
  have hwet : point z ∈ wetRegion w ((n:ℝ)/D) := ⟨z,ht',by simp⟩
  obtain ⟨x,hx',he⟩ := hx.2 hwet
  have hu' : ‖x‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hx')
  have hnorm := congrArg (fun a : Plane ↦ ‖a‖) he
  dsimp only at hnorm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),point_norm,hr] at hnorm
  have hpos := div_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) hd
  have hlt := mul_lt_mul_of_pos_right hd' hpos
  rw [mul_div_cancel₀ _ hd.ne'] at hlt
  linarith only [hlt,hnorm,mul_le_mul_of_nonneg_left hu' (show 0 ≤ (1+1/2)*((n:ℝ)/D)
    by positivity)]

theorem NoFiniteLaw.ae {K : Set Plane} (hn : NoFiniteLaw K) (hK : IsCompact K)
    (ν : ProbabilityMeasure ℝ≥0) (k : ℕ) (hf : FewAtoms ν k) :
    ∀ᵐ w ∂field ν, ¬ShapeInclusions K w := by
  obtain ⟨S,hs,hμ⟩ := hf
  let M := S.sup id + 1
  have hM : 0 < M := by unfold M; positivity
  have ha : ∀ᵐ t ∂ν.toMeasure, t ∈ S := mem_ae_iff.mpr hμ
  have hb : ∀ᵐ t ∂ν.toMeasure, t ≤ M := ha.mono fun t ht ↦
    (Finset.le_sup (f := id) ht).trans (le_add_of_nonneg_right zero_le)
  rcases lt_or_ge (ν {0}) bondThreshold with hν | hν
  · let μ : AdmissibleLaw := ⟨ν,ne_top_of_le_ne_top ENNReal.coe_ne_top (momentSq_bounded hb),hν⟩
    filter_upwards [normalized_limit.ae_shape_iff μ hK] with w hw
    exact fun h ↦ hn μ k ⟨S,hs,hμ⟩ (hw.mp h)
  exact compact_exclusion hK hM hb hν

theorem finite_agreement_ae {D : Set Direction} (hD : D.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      (∀ᵐ w ∂field μ.val, ShapeInclusions (limitShape μ) w) ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧
          (∀ᵐ w ∂field (ν y).val, ShapeInclusions (limitShape (ν y)) w) ∧
          (∀ ρ : ProbabilityMeasure ℝ≥0, ∀ k : ℕ, FewAtoms ρ k →
            ∀ᵐ w ∂field ρ, ¬ShapeInclusions (limitShape (ν y)) w) ∧
          ∀ v ∈ D, ProofAtlas.FPP.radius (limitShape μ) v =
            ProofAtlas.FPP.radius (limitShape (ν y)) v := by
  obtain ⟨μ,hμ,hw,ν,hν,hi,h⟩ := finite_agreement hD hε
  exact ⟨μ,hμ,hw,ae_limitShape μ,ν,hν,hi,fun y ↦
    ⟨(h y).1,ae_limitShape _, (h y).2.1.ae (limitShape_compact _), (h y).2.2⟩⟩

end ProofAtlas.FPP.Interpolation

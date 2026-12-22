module

public import ProofAtlas.FPP.Stages

/-! # Exact singleton masses and scaling of a rational stage -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

variable {P : Code} {u y : ℚ}

theorem mass_eq (h : valid P u) (y : ℚ) :
    volume.real ({t | X P t = (y:ℝ)} ∩ Ioc 0 u) = (mass P u y : ℝ) := by
  induction P generalizing u with
  | nil =>
    have hu : (0:ℝ) ≤ u := Rat.cast_nonneg.mpr (cap_pos h).le
    by_cases hy : 1 = y
    · subst y
      simp [X,mass,Real.volume_real_Ioc,max_eq_left hu]
    · have : (1:ℝ) ≠ y := by exact_mod_cast hy
      simp [X,mass,hy,this]
  | cons a P ih =>
    rcases a with ⟨r,x⟩
    obtain ⟨⟨hr,_⟩,hp⟩ := valid_cons.mp h
    have h₀ : (0:ℝ) < r := Rat.cast_pos.mpr (cap_pos hp)
    have h₁ : (r:ℝ) < u := Rat.cast_lt.mpr hr
    let A := {t | X P t = (y:ℝ)} ∩ Ioc 0 r
    have hm : MeasurableSet A :=
      (measurableSet_eq_fun (X_measurable _) measurable_const).inter measurableSet_Ioc
    by_cases he : x=y
    · subst x
      have hs : {t | X ((r,y)::P) t = (y:ℝ)} ∩ Ioc 0 u = Ioc (r:ℝ) u ∪ A := by
        ext t
        simp only [A,mem_inter_iff, mem_union, mem_ofPred_eq, mem_Ioc,X]
        split <;> grind
      have hd : Disjoint (Ioc (r:ℝ) u) A := disjoint_left.mpr fun _ ht ha => ht.1.not_ge ha.2.2
      have ha : volume A ≠ ⊤ := (measure_mono (show A ⊆ Ioc 0 (r:ℝ) from inter_subset_right)
        |>.trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
      rw [hs,measureReal_union hd hm (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) ha,Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr h₁.le), show volume.real A = _ from ih hp]
      simp [mass]
    · have hh : (x:ℝ) ≠ y := by exact_mod_cast he
      have hs : {t | X ((r,x)::P) t = (y:ℝ)} ∩ Ioc 0 u = A := by
        ext t
        simp only [A,mem_inter_iff,mem_ofPred_eq,mem_Ioc,X]
        split <;> grind
      rw [hs,show volume.real A = _ from ih hp]
      simp [mass,he]

theorem halves_bounded (h : valid P 1) :
    ∀ᵐ t ∂(scale (edgeLaw (X P)).val 2⁻¹).toMeasure, t ≤ 1 := by
  have hm := (X_bounded h).support fun t => (X_bound h t).2
  rw [← (scale_law (edgeLaw (X P)).val 2⁻¹).map_eq,ae_map_iff (scale_law (edgeLaw (X P)).val 2⁻¹).measurable.aemeasurable
    measurableSet_Iic]
  refine hm.mono fun t ht => ?_
  rw [inv_mul_le_iff₀ (by norm_num : (0:ℝ≥0) < 2),mul_one]
  simpa using ht.2

def halfLaw (h : valid P 1) : normalizedLaws :=
  ⟨scale (edgeLaw (X P)).val 2⁻¹, (momentSq_bounded (halves_bounded h)).trans_eq (by simp)⟩

theorem undo_half (h : valid P 1) :
    (edgeLaw (X P)).val = scale (halfLaw h).val 2 := by
  simp [halfLaw,scale_scale,scale_one]

theorem half_time (h : valid P 1) (z : Plane) :
    lawTime (edgeLaw (X P)) z = 2 * planeTime (halfLaw h) z := by
  simpa using lawTime_scaled _ _ (by norm_num : (0:ℝ≥0) < 2) (undo_half h) z

theorem half_mass (h : valid P 1) {x : ℝ≥0} (hx : (x:ℝ) = y) :
    ((halfLaw h).val {x} : ℝ) = (mass P 1 (2*y) : ℝ) := by
  rw [← ENNReal.coe_toReal,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change ((scale (edgeLaw (X P)).val 2⁻¹).toMeasure {x}).toReal = _
  rw [← (scale_law (edgeLaw (X P)).val 2⁻¹).map_eq,Measure.map_apply (scale_law (edgeLaw (X P)).val 2⁻¹).measurable
    (measurableSet_singleton _),← (X_bounded h).law.map_eq,
    Measure.map_apply (X_measurable _).real_toNNReal
      ((scale_law (edgeLaw (X P)).val 2⁻¹).measurable (measurableSet_singleton _))]
  have he : (fun t => (X P t).toNNReal) ⁻¹'
      ((fun a : ℝ≥0 => 2⁻¹*a) ⁻¹' {x}) = {t | X P t = (↑(2*y:ℚ):ℝ)} := by
    ext t
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,
      ← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat,
      Real.coe_toNNReal _ ((X_bounded h).nonneg _)]
    rw [hx,Rat.cast_mul,Rat.cast_ofNat]
    constructor <;> intro hh <;> linarith
  rw [he,← Measure.real,Rounding.uniform,measureReal_restrict_apply
    (measurableSet_eq_fun (X_measurable _) measurable_const)]
  simpa using mass_eq h (2*y)

end ProofAtlas.FPP.Exclusion

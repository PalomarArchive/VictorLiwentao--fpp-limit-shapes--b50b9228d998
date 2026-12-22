module

public import ProofAtlas.FPP.Cluster

/-! # Coupling percolation fields by independently opening more bonds -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Explore

theorem draws_pair_law {A : Type*} [MeasurableSpace A] (ν ρ : ProbabilityMeasure A) :
    HasLaw (fun p : (Bond → A) × (Bond → A) ↦ fun e ↦ (p.1 e, p.2 e))
      (draws (ν.toMeasure.prod ρ.toMeasure)) ((draws ν.toMeasure).prod (draws ρ.toMeasure)) := by
  let P : Bool → Measure A := fun i ↦ if i then ν.toMeasure else ρ.toMeasure
  have hp : ∀ i, IsProbabilityMeasure (P i) := by
    intro i
    cases i <;> simp only [P, Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  let M := Measure.infinitePi fun e : Bool × Bond ↦ P e.1
  let N := Measure.infinitePi fun e : Bond × Bool ↦ P e.2
  let X : (Bool × Bond → A) → (Bond → A) × (Bond → A) :=
    fun u ↦ (fun e ↦ u (true, e), fun e ↦ u (false,e))
  let Y : (Bool × Bond → A) → (Bond → A × A) :=
    fun u e ↦ (u (true,e), u (false,e))
  have hx : M.map X = (draws ν.toMeasure).prod (draws ρ.toMeasure) := by
    change M.map ((fun f : Bool → (Bond → A) ↦ (f true, f false)) ∘
      (MeasurableEquiv.curry Bool Bond A)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    unfold M
    rw [Measure.infinitePi_map_curry (fun i (_ : Bond) ↦ P i),
      Measure.infinitePi_map_eval_prod (by decide : true ≠ false)]
    rfl
  have hy : M.map Y = draws (ν.toMeasure.prod ρ.toMeasure) := by
    let T : (Bool × Bond → A) → (Bond × Bool → A) := fun u p ↦ u (p.2,p.1)
    have ht : M.map T = N := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun p : Bool × Bond ↦ P p.1) (Equiv.prodComm Bond Bool).injective
    let v := fun f : Bond → Bool → A ↦ fun e ↦ (f e true, f e false)
    change M.map (v ∘ (MeasurableEquiv.curry Bond Bool A) ∘ T) = _
    rw [← Measure.map_map (by unfold v; fun_prop) (by unfold T; fun_prop),
      ← Measure.map_map (by fun_prop) (by unfold T; fun_prop), ht]
    unfold N v
    rw [Measure.infinitePi_map_curry (fun (_ : Bond) i ↦ P i),
      Measure.infinitePi_map_pi _ (f := fun _ (u : Bool → A) ↦ (u true, u false))
        (by intros; fun_prop)]
    simp_rw [Measure.infinitePi_map_eval_prod (by decide : true ≠ false)]
    rfl
  refine ⟨by fun_prop, ?_⟩
  rw [← hx, Measure.map_map (by fun_prop) (by unfold X; fun_prop)]
  exact hy

theorem pair_law (ν ρ : ProbabilityMeasure ℝ≥0) :
    HasLaw (fun p : Environment × Environment ↦ fun e ↦ (p.1 e, p.2 e))
      (draws (ν.toMeasure.prod ρ.toMeasure)) ((field ν).prod (field ρ)) :=
  draws_pair_law ν ρ

def overlay (ν ρ : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨(ν.toMeasure.prod ρ.toMeasure).map (fun a ↦ min a.1 a.2),
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

def joinFields (p : Environment × Environment) : Environment :=
  fun e ↦ min (p.1 e) (p.2 e)

@[fun_prop] theorem joinFields_measurable : Measurable joinFields := by
  unfold joinFields
  fun_prop

theorem overlay_law (ν ρ : ProbabilityMeasure ℝ≥0) :
    HasLaw joinFields (field (overlay ν ρ)) ((field ν).prod (field ρ)) := by
  have h : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ min p.1 p.2) := by fun_prop
  exact (field_law (ρ := overlay ν ρ) (P := ν.toMeasure.prod ρ.toMeasure) h
    ⟨h.aemeasurable,rfl⟩).comp (pair_law ν ρ)

theorem overlay_zero_le (ν ρ : ProbabilityMeasure ℝ≥0) :
    overlay ν ρ {0} ≤ ν {0} + ρ {0} := by
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_add]
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change ((ν.toMeasure.prod ρ.toMeasure).map (fun a ↦ min a.1 a.2)) {0} ≤ _
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  refine le_trans (measure_mono (t := (({0} : Set ℝ≥0) ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ≥0))) ?_)
    ((measure_union_le _ _).trans_eq ?_)
  · rintro ⟨a,b⟩ h
    change min a b = 0 at h
    rcases le_total a b with hab | hba
    · exact Or.inl ⟨(min_eq_left hab).symm.trans h,mem_univ _⟩
    · exact Or.inr ⟨mem_univ _,(min_eq_right hba).symm.trans h⟩
  · rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]

theorem bernoulli_zero {p : ℝ≥0} (hp : p ≤ 1) : bernoulli p {0} = p := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (Rounding.uniform.map (openMark p)) {0} = _
  rw [Measure.map_apply (openMark_measurable p) (measurableSet_singleton _),
    ← Rounding.uniform_le hp]
  congr 1
  ext x
  simp [openMark]

def Increasing (E : Set Environment) : Prop :=
  ∀ ⦃w v : Environment⦄, w ∈ E → (∀ e, w e = 0 → v e = 0) → v ∈ E

theorem connected_increasing (U : Set Vertex) (x y : Vertex) :
    Increasing (connected U x y) := fun _ _ h hwv ↦ Link.mono h Subset.rfl (fun e _ ↦ hwv e)

theorem escape_increasing (n : ℕ) : Increasing (escape n) := by
  rintro w v ⟨z,hz,hl⟩ hwv
  exact ⟨z,hz,hl.mono Subset.rfl (fun e _ ↦ hwv e)⟩

theorem Increasing.bernoulli_prob {E : Set Environment} (h : Increasing E)
    (hm : MeasurableSet E) (ν : ProbabilityMeasure ℝ≥0) :
    field ν E = field (bernoulli (ν {0})) E := by
  refine Eq.trans ?_ ((field_law indicatorCost_measurable (indicatorCost_law ν)).measure_eq
    (p := fun w ↦ w ∈ E) hm)
  change field ν E = field ν {w | indicatorCost ∘ w ∈ E}
  congr 1
  ext w
  exact ⟨fun hw ↦ h hw (fun e he ↦ by simp [indicatorCost,he]),
    fun hw ↦ h hw (fun e he ↦ by simpa [indicatorCost] using he)⟩

theorem Increasing.le_of_zero_le {E : Set Environment} (h : Increasing E)
    (hm : MeasurableSet E) {ν ρ : ProbabilityMeasure ℝ≥0} (hνρ : ν {0} ≤ ρ {0}) :
    (field ν).real E ≤ (field ρ).real E := by
  have hp (p : ℝ≥0) : field (bernoulli p) E =
      draws Rounding.uniform {u | openMark p ∘ u ∈ E} :=
    ((field_law (P := Rounding.uniform) (ρ := bernoulli p) (openMark_measurable p)
      ⟨(openMark_measurable p).aemeasurable,rfl⟩).measure_eq (p := fun w ↦ w ∈ E) hm).symm
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [h.bernoulli_prob hm ν,h.bernoulli_prob hm ρ,hp,hp]
  apply measure_mono
  intro u hu
  apply h hu
  intro e he
  simp [openMark] at he ⊢
  exact he.trans (NNReal.coe_le_coe.mpr hνρ)

theorem Increasing.overlay_le {E : Set Environment} (h : Increasing E)
    (hm : MeasurableSet E) (ν ρ : ProbabilityMeasure ℝ≥0) :
    (field ν).real E ≤ (field (overlay ν ρ)).real E := by
  have hsub : E ×ˢ (univ : Set Environment) ⊆ joinFields ⁻¹' E := by
    intro p hp
    exact h hp.1 fun e he ↦ by simp [joinFields, he]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have hl := overlay_law ν ρ
  rw [← hl.map_eq, Measure.map_apply joinFields_measurable hm]
  refine le_trans ?_ (measure_mono hsub)
  rw [Measure.prod_prod, measure_univ, mul_one]

theorem flux_overlay_le (ν ρ : ProbabilityMeasure ℝ≥0) (K : Finset Vertex) :
    flux ν K ≤ flux (overlay ν ρ) K :=
  Finset.sum_le_sum fun _ _ ↦ (connected_increasing ..).overlay_le (link_measurable ..) ν ρ

end Explore

end ProofAtlas.FPP.Lattice

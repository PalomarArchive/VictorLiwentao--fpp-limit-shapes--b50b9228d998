module

public import ProofAtlas.FPP.Polar
public import ProofAtlas.FPP.Constant
public import ProofAtlas.FPP.Overlay

/-! # An explicit one-cell lower certificate -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

def star : Finset Bond := {s(0,(1,0)),s(0,(0,1)),s(0,(-1,0)),s(0,(0,-1))}

theorem star_card : star.card = 4 := by decide

theorem mem_star_iff {e : Bond} :
    e ∈ star ↔ ∃ y : Vertex, taxicab 0 y = 1 ∧ s(0,y) = e := by
  constructor
  · simp only [star,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(1,0),by decide,rfl⟩
    · exact ⟨(0,1),by decide,rfl⟩
    · exact ⟨(-1,0),by decide,rfl⟩
    · exact ⟨(0,-1),by decide,rfl⟩
  rintro ⟨⟨x,y⟩,h,rfl⟩
  simp [taxicab] at h
  rcases (show x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 ∨ x = -1 ∧ y = 0 ∨
    x = 0 ∧ y = -1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [star]

theorem route_origin {U : Set Vertex} {y : Vertex} {l : List Bond}
    (h : Route U 0 y l) : y = 0 ∨ ∃ e ∈ star, e ∈ l := by
  induction h with
  | stay => exact Or.inl rfl
  | @snoc y z l _ _ hd ih =>
    right
    rcases ih with rfl | ⟨e,he,hel⟩
    · exact ⟨_,mem_star_iff.mpr ⟨z,hd,rfl⟩,List.mem_cons_self⟩
    exact ⟨e,he,List.mem_cons_of_mem _ hel⟩

def checkForm : Plane →ₗ[ℝ] ℝ := coord (1/8,0)

theorem star_crossing {w : Environment} (hw : ∀ e, w e = 0 ∨ w e = 1) :
    w ∈ crossing 1 1 checkForm (1/2) ↔ ∃ e ∈ star, w e = 0 := by
  simp only [crossing,mem_iUnion,mem_ofPred_eq,cheap,exists_prop]
  constructor
  · rintro ⟨x,hx,y,⟨_,hy⟩,l,hl,hc⟩
    have hx0 : x = 0 := by
      simp [enlarged,window] at hx
      ext <;> simp <;> omega
    subst x
    simp only [sub_zero,one_mul] at hy hc
    rcases route_origin hl with rfl | ⟨e,he,hel⟩
    · simp [radius] at hy
    refine ⟨e,he,(hw e).resolve_right fun h => ?_⟩
    have hu : (y.1 : ℝ) ≤ 1 := by
      exact_mod_cast (show y.1 ≤ 1 by unfold radius at hy; omega)
    have hle : w e ≤ (l.map w).sum := List.single_le_sum (fun _ _ => zero_le) (w e)
      (List.mem_map_of_mem hel)
    rw [h] at hle
    have hle' : 1 ≤ ((l.map w).sum : ℝ) := by exact_mod_cast hle
    norm_num [checkForm,coord_apply,point] at hc
    linarith
  · rintro ⟨e,he,h⟩
    obtain ⟨y,hy,rfl⟩ := mem_star_iff.mp he
    have hya : taxicab 0 y = 1 := hy
    simp [taxicab] at hy
    have he : y ∈ enlarged 1 1 0 := by
      simp [enlarged,window]
      omega
    refine ⟨0,by norm_num [enlarged,window],y,⟨he,?_⟩,[s(0,y)],.snoc
      (.stay (by norm_num [enlarged,window])) he hya,?_⟩
    · simp only [radius,sub_zero,one_mul]; omega
    · have hlo : (-1 : ℝ) ≤ y.1 := by exact_mod_cast (show -1 ≤ y.1 by omega)
      norm_num [h,checkForm,coord_apply,point]
      linarith

theorem zero_one_bernoulli (p : ℝ≥0) :
    ∀ᵐ x ∂(bernoulli p).toMeasure, x = 0 ∨ x = 1 := by
  exact (ae_map_iff (openMark_measurable p).aemeasurable
    ((measurableSet_singleton 0).union (measurableSet_singleton 1))).mpr
      (ae_of_all _ fun x => by
        change openMark p x = 0 ∨ openMark p x = 1
        unfold openMark; split <;> simp)

def binary (p : ℝ≥0) : normalizedLaws :=
  ⟨bernoulli p, (momentSq_bounded (M := 1) (ν := bernoulli p)
    ((zero_one_bernoulli p).mono fun _ h => h.elim
      (fun h => h.le.trans zero_le) Eq.le)).trans_eq (by simp)⟩

def zeroAt (e : Bond) : Set Environment := {w | w e = 0}

theorem zeroAt_mass {p : ℝ≥0} (hp : p ≤ 1) (e : Bond) :
    field (bernoulli p) (zeroAt e) = p := by
  have hm : MeasurableSet {x : ℝ≥0 | x = 0} := measurableSet_singleton _
  nth_rw 2 [← Explore.bernoulli_zero hp]
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (field_eval (bernoulli p) e).measure_eq (p := fun x => x = 0) hm

theorem star_event (p : ℝ≥0) :
    field (bernoulli p) (crossing 1 1 checkForm (1/2)) =
      field (bernoulli p) (⋃ e ∈ star, zeroAt e) := by
  apply measure_congr
  have hw : ∀ᵐ w : Environment ∂field (bernoulli p), ∀ e, w e = 0 ∨ w e = 1 :=
    ae_all_iff.mpr fun e =>
      (measurePreserving_eval_infinitePi (fun _ : Bond => (bernoulli p).toMeasure) e).quasiMeasurePreserving.ae (zero_one_bernoulli p)
  filter_upwards [hw] with w hw
  simp only [mem_iUnion,exists_prop,zeroAt,mem_ofPred_eq,star_crossing hw]

theorem star_chance {p : ℝ≥0} (hp : p ≤ 1) :
    field (bernoulli p) (crossing 1 1 checkForm (1/2)) = 1 - (1 - (p:ℝ≥0∞))^4 := by
  rw [star_event]
  have h : MeasurableSet (⋂ e ∈ star, (zeroAt e)ᶜ) := MeasurableSet.biInter star.countable_toSet
    fun e _ => (show MeasurableSet (zeroAt e) from
      measurable_pi_apply e (measurableSet_singleton 0)).compl
  have hi : field (bernoulli p) (⋂ e ∈ star, (zeroAt e)ᶜ) =
      ∏ e ∈ star, field (bernoulli p) (zeroAt e)ᶜ := by
    apply (field_indep (bernoulli p)).meas_biInter
    exact fun e _ => ⟨({0} : Set ℝ≥0)ᶜ,(measurableSet_singleton _).compl,rfl⟩
  rw [show (⋃ e ∈ star, zeroAt e) = (⋂ e ∈ star, (zeroAt e)ᶜ)ᶜ by simp,
    prob_compl_eq_one_sub h, hi]
  have he (e : Bond) : field (bernoulli p) (zeroAt e)ᶜ = 1 - (p:ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub (show MeasurableSet (zeroAt e) from
      measurable_pi_apply e (measurableSet_singleton 0)), zeroAt_mass hp]
  simp_rw [he,Finset.prod_const,star_card]

theorem star_union_bound {p : ℝ≥0} (hp : p ≤ 1) :
    field (bernoulli p) (crossing 1 1 checkForm (1/2)) ≤ 4 * (p:ℝ≥0∞) := by
  rw [star_event]
  refine (measure_biUnion_finset_le star zeroAt).trans_eq ?_
  simp [zeroAt_mass hp,star_card]

theorem check_threshold : threshold 1 (1/8) (1/2) = ((100:ℝ≥0∞)⁻¹)^63 := by
  have h : exponent 1 (1/8) (1/2) = 63 := by
    rw [exponent,card_colors,Nat.ceil_eq_iff (by decide)]
    norm_num
  rw [threshold,h,card_colors]
  norm_num

def tiny : ℝ≥0 := 1 / 2^500

theorem check_passes : 4 * (tiny:ℝ≥0∞) < threshold 1 (1/8) (1/2) := by
  rw [check_threshold,← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_pow,ENNReal.toReal_inv]
  unfold tiny
  rw [show 500 = 100*5 by decide, pow_mul]
  norm_num

theorem tiny_lower : 1/8 ≤ planeTime (binary tiny) (1,0) := by
  have h : tiny ≤ 1 := by
    unfold tiny
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have hq (v : Plane) : checkForm v ≤ 1/8 * ‖v‖ := by
    simp only [checkForm,coord_apply,zero_mul,add_zero,Prod.norm_def,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_left _ _)) (by norm_num)
  have hc := lower_certificate (binary tiny) (by decide : 0 < 1) (by decide : 0 < 1)
    (by norm_num : (0:ℝ) ≤ 1/8) hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) ((star_union_bound h).trans check_passes.le) (1,0)
  simpa [checkForm,coord_apply] using hc

end Examples

end ProofAtlas.FPP.Lattice

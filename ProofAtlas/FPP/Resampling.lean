module

public import ProofAtlas.FPP.Labels

/-! # Coupling labelled laws by independent resampling

Choose a constant resampling probability from the distance between
the two label distributions and the common lower mass bound. One
independent random variable per bond determines whether to keep the old
label or use a fresh one. This uniform bound works even for ties at a
given atom and under selection of a path depending on all old labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Resample

variable {k : ℕ} {M b : ℝ} {a ρ : ℝ≥0} {ν ν' : AdmissibleLaw} {u v : LabelData k}

abbrev Label (k : ℕ) := Fin (k+1)

def padded (p : Fin k → ℝ) (r : ℝ) : Measure (Label k) :=
  ENNReal.ofReal r • Measure.dirac 0 + ∑ i, ENNReal.ofReal (p i) • Measure.dirac i.succ

theorem padded_zero (p : Fin k → ℝ) (r : ℝ) : padded p r {0} = ENNReal.ofReal r := by
  simp only [padded, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  simp [Set.indicator]

theorem padded_succ (p : Fin k → ℝ) (r : ℝ) (j : Fin k) :
    padded p r {j.succ} = ENNReal.ofReal (p j) := by
  simp only [padded, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  simp [Set.indicator, (Fin.succ_ne_zero j).symm]

theorem padded_total (p : Fin k → ℝ) (r : ℝ) (hp : ∀ i, 0 ≤ p i) (hr : 0 ≤ r)
    (hs : r + ∑ i, p i = 1) : padded p r univ = 1 := by
  simp only [padded, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i)]
  rw [← ENNReal.ofReal_add hr (Finset.sum_nonneg (fun i _ ↦ hp i)), hs, ENNReal.ofReal_one]

def labels (h : Labelled ν u) : ProbabilityMeasure (Label k) :=
  ⟨padded u.2 0, ⟨padded_total _ _ h.2.1 le_rfl (by rw [zero_add, h.2.2.1])⟩⟩

def observe (u : LabelData k) : Label k → ℝ≥0 :=
  Fin.cons (α := fun _ ↦ ℝ≥0) 0 fun i ↦ (u.1 i).toNNReal

theorem observe_law (h : Labelled ν u) :
    HasLaw (observe u) ν.val.toMeasure (labels h).toMeasure := by
  classical
  have hm := measurable_of_countable (observe u)
  refine ⟨hm.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, h.2.2.2]
  change padded u.2 0 _ = _
  simp only [padded, ENNReal.ofReal_zero, zero_smul, zero_add, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (hm hA), Measure.dirac_apply' _ hA]
  have he : (i.succ : Label k) ∈ observe u ⁻¹' A ↔ (u.1 i).toNNReal ∈ A := by
    change observe u i.succ ∈ A ↔ _
    rw [observe, Fin.cons_succ]
  simp only [Set.indicator,Pi.one_apply]
  exact congrArg (fun d : ℝ≥0∞ ↦ ENNReal.ofReal (u.2 i) * d) (if_congr he rfl rfl)

def chance (b : ℝ) (u v : LabelData k) : ℝ := min 1 (dist u v / b)

def residual (b : ℝ) (u v : LabelData k) (i : Fin k) :=
  v.2 i - (1 - chance b u v) * u.2 i

theorem chance_nonneg (hb : 0 < b) (u v : LabelData k) : 0 ≤ chance b u v :=
  le_min zero_le_one (div_nonneg dist_nonneg hb.le)

theorem chance_le (b : ℝ) (u v : LabelData k) : chance b u v ≤ 1 :=
  min_le_left ..

theorem residual_nonneg (hb : 0 < b) (hu : LabelPatch M b a ρ ν u)
    (hv : LabelPatch M b a ρ ν' v) (i : Fin k) : 0 ≤ residual b u v i := by
  rw [residual, sub_nonneg, sub_mul, one_mul]
  rcases le_total 1 (dist u v / b) with h | h
  · rw [chance, min_eq_left h, one_mul, sub_self]
    exact hv.1.2.1 i
  rw [chance, min_eq_right h]
  have ht : u.2 i - v.2 i ≤ dist u v :=
    (le_abs_self _).trans (LabelData.prob_dist u v i)
  have he := mul_le_mul_of_nonneg_left (hu.2.2.1 i) (div_nonneg dist_nonneg hb.le (a := dist u v))
  rw [div_mul_cancel₀ _ hb.ne'] at he
  linarith


def noise (hb : 0 < b) (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v) :
    ProbabilityMeasure (Label k) :=
  ⟨padded (residual b u v) (1 - chance b u v),
    ⟨padded_total _ _ (residual_nonneg hb hu hv) (sub_nonneg.mpr (chance_le ..)) (by
      unfold residual
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu.1.2.2.1, hv.1.2.2.1]
      ring)⟩⟩

def redraw (p : Label k × Label k) := if p.2 = 0 then p.1 else p.2

theorem redraw_law (hb : 0 < b) (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v) :
    HasLaw redraw (labels hv.1).toMeasure
      ((labels hu.1).toMeasure.prod (noise hb hu hv).toMeasure) := by
  have hm := measurable_of_countable (@redraw k)
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton (fun j ↦ ?_)⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  induction j using Fin.cases with
  | zero =>
    have heq : (@redraw k) ⁻¹' {0} = ({0} : Set (Label k)) ×ˢ {0} := by
      ext ⟨x,y⟩
      by_cases h : y = 0 <;> simp [redraw,h]
    rw [heq,Measure.prod_prod]
    change padded u.2 0 {0} * _ = padded v.2 0 {0}
    rw [padded_zero,padded_zero,ENNReal.ofReal_zero,zero_mul]
  | succ i =>
    have heq : (@redraw k) ⁻¹' {i.succ} = ({i.succ} : Set (Label k)) ×ˢ {0} ∪
        (univ : Set (Label k)) ×ˢ {i.succ} := by
      ext ⟨x,y⟩
      by_cases h : y = 0 <;> simp [redraw,h,(Fin.succ_ne_zero i).symm]
    have hd : Disjoint (({i.succ} : Set (Label k)) ×ˢ {0})
        ((univ : Set (Label k)) ×ˢ {i.succ}) := by
      exact disjoint_left.mpr fun p hp hq ↦ i.succ_ne_zero
        ((mem_singleton_iff.mp hq.2).symm.trans hp.2)
    rw [heq,measure_union hd (MeasurableSet.univ.prod (measurableSet_singleton _)),
      Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
    change padded u.2 0 {i.succ} * padded (residual b u v) (1-chance b u v) {0} +
      padded (residual b u v) (1-chance b u v) {i.succ} = padded v.2 0 {i.succ}
    rw [padded_succ,padded_zero,padded_succ,padded_succ,
      ← ENNReal.ofReal_mul (hu.1.2.1 i),← ENNReal.ofReal_add
        (mul_nonneg (hu.1.2.1 i) (sub_nonneg.mpr (chance_le ..))) (residual_nonneg hb hu hv _)]
    congr 1
    unfold residual
    ring

abbrev Configuration (k : ℕ) := Bond → Label k

def original (u : LabelData k) (l : Configuration k) : Environment := observe u ∘ l

def updated (v : LabelData k) (l r : Configuration k) : Environment :=
  fun e ↦ observe v (redraw (l e, r e))

theorem original_law (hu : Labelled ν u) :
    HasLaw (original u) (field ν.val) (draws (labels hu).toMeasure) :=
  field_law (measurable_of_countable _) (observe_law hu)

theorem updated_law (hb : 0 < b) (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v) :
    HasLaw (Function.uncurry (updated v)) (field ν'.val)
      ((draws (labels hu.1).toMeasure).prod (draws (noise hb hu hv).toMeasure)) :=
  (field_law (measurable_of_countable _) ((observe_law hv.1).comp (redraw_law hb hu hv))).comp
    (Explore.draws_pair_law _ _)

theorem observe_le (hM : 0 < M) (hu : LabelPatch M b a ρ ν u) (i : Label k) :
    (observe u i : ℝ) ≤ M := by
  induction i using Fin.cases with
  | zero => simpa [observe] using hM.le
  | succ j => simpa [observe, Real.coe_toNNReal _ (hu.1.1 j)] using hu.2.1 j

theorem observe_sub_le (hu : Labelled ν u) (hv : Labelled ν' v) (i : Label k) :
    (observe v i : ℝ) - observe u i ≤ dist u v := by
  induction i using Fin.cases with
  | zero => simp [observe]
  | succ j =>
    rw [observe,observe,Fin.cons_succ,Fin.cons_succ,Real.coe_toNNReal _ (hu.1 j),
      Real.coe_toNNReal _ (hv.1 j)]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (LabelData.location_dist u v j))

theorem noise_mass (hb : 0 < b) (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (e : Bond) :
    (draws (noise hb hu hv).toMeasure).real {r : Configuration k | r e ≠ 0} = chance b u v := by
  let P := (noise hb hu hv).toMeasure
  have hm : MeasurableSet {r : Configuration k | r e = 0} :=
    measurable_pi_apply _ (measurableSet_singleton _)
  have he : draws P {r : Configuration k | r e = 0} = P {0} :=
    (measurePreserving_eval_infinitePi (fun _ : Bond ↦ P) e).hasLaw.measure_eq
      (p := fun i ↦ i = 0) (measurableSet_singleton _)
  change (draws P).real {r : Configuration k | r e = 0}ᶜ = _
  rw [probReal_compl_eq_one_sub hm, Measure.real, he]
  change 1 - (padded (residual b u v) (1 - chance b u v) {0}).toReal = _
  rw [padded_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr (chance_le ..))]
  ring

def extra (M b : ℝ) (u v : LabelData k) := (1 + M/b) * dist u v

theorem extra_nonneg (hM : 0 < M) (hb : 0 < b) (u v : LabelData k) :
    0 ≤ extra M b u v := by unfold extra; positivity

theorem updated_integrable (v : LabelData k) (l : Configuration k) (e : Bond)
    (P : ProbabilityMeasure (Label k)) :
    Integrable (fun r ↦ (updated v l r e : ℝ)) (draws P.toMeasure) := by
  have hu : Integrable (fun i : Label k ↦ (observe v (redraw (l e,i)) : ℝ)) P.toMeasure :=
    Integrable.of_finite
  exact (measurePreserving_eval_infinitePi (fun _ : Bond ↦ P.toMeasure) e).hasLaw.integrable_comp hu

theorem expected_update (hM : 0 < M) (hb : 0 < b)
    (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (l : Configuration k) (e : Bond) :
    (∫ r, (updated v l r e : ℝ) ∂draws (noise hb hu hv).toMeasure) ≤
      (original u l e : ℝ) + extra M b u v := by
  let A := {r : Configuration k | r e ≠ 0}
  have hA : MeasurableSet A := (measurable_pi_apply e (measurableSet_singleton _)).compl
  let g := A.indicator (fun _ ↦ M)
  let c := (original u l e : ℝ) + dist u v
  have hc : 0 ≤ c := add_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have hle (r : Configuration k) : (updated v l r e : ℝ) ≤ c + g r := by
    by_cases hr : r e = 0
    · have hmem : r ∉ A := by simp [A,hr]
      rw [show g r = 0 from indicator_of_notMem hmem _,add_zero]
      simp only [updated,redraw,hr,↓reduceIte,c,original,Function.comp_def]
      linarith [observe_sub_le hu.1 hv.1 (l e)]
    · have hmem : r ∈ A := hr
      rw [show g r = M from indicator_of_mem hmem _]
      exact (observe_le hM hv _).trans (le_add_of_nonneg_left hc)
  have hg : Integrable g (draws (noise hb hu hv).toMeasure) :=
    (integrable_const M).indicator hA
  refine le_trans (integral_mono (updated_integrable _ _ _ _) ((integrable_const c).add hg) hle) ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) hg, integral_const, probReal_univ, one_smul,
    show g = A.indicator (fun _ ↦ M) from rfl, integral_indicator_const M hA]
  rw [show (draws (noise hb hu hv).toMeasure).real A = chance b u v from noise_mass hb hu hv e,
    smul_eq_mul, extra]
  unfold c
  have hle' : chance b u v ≤ dist u v / b := min_le_right ..
  calc
    _ ≤ _ + (dist u v / b) * M := add_le_add_right (mul_le_mul_of_nonneg_right hle' hM.le) _
    _ = _ := by ring

theorem cost_integrable (v : LabelData k) (l : Configuration k) (p : List Bond)
    (P : ProbabilityMeasure (Label k)) :
    Integrable (fun r ↦ ((p.map (updated v l r)).sum : ℝ)) (draws P.toMeasure) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [List.map_cons, List.sum_cons, NNReal.coe_add]
    exact (updated_integrable v l e P).add ih

/-- No choice of a path as a measurable function of the environment
is needed. The bound is first proved for every fixed list of edges. -/
theorem expected_path (hM : 0 < M) (hb : 0 < b)
    (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (l : Configuration k) (p : List Bond) :
    (∫ r, ((p.map (updated v l r)).sum : ℝ) ∂draws (noise hb hu hv).toMeasure) ≤
      ((p.map (original u l)).sum : ℝ) + extra M b u v * p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [List.map_cons, List.sum_cons, NNReal.coe_add, List.length_cons, Nat.cast_succ]
    rw [integral_add (updated_integrable _ _ _ _) (cost_integrable _ _ _ _)]
    linarith only [expected_update hM hb hu hv l e, ih]

end Resample

end ProofAtlas.FPP.Lattice

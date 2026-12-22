module

public import ProofAtlas.FPP.Labels

/-!
# Countable parameter cover of the laws supported on at most k points

Use positive labels and record only j−1 probabilities for a law with j
positive labels. The remaining probability follows from normalization.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Concentration on a set of cardinality at most k, with arbitrary atoms
and probabilities. -/
def FewAtoms (ν : ProbabilityMeasure ℝ≥0) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ≥0, S.card ≤ k ∧ ν.toMeasure (S : Set ℝ≥0)ᶜ = 0

namespace Atoms

variable {k j : ℕ} {ν : AdmissibleLaw}

private theorem restrict_finite (μ : Measure ℝ≥0) (S : Finset ℝ≥0) :
    μ.restrict (S : Set ℝ≥0) = ∑ x ∈ S, μ {x} • Measure.dirac x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.coe_insert, ← singleton_union, Measure.restrict_union
      (Set.disjoint_singleton_left.mpr hx) S.measurableSet, ih,
      Measure.restrict_singleton, Finset.sum_insert hx]

theorem labels_of_few (h : FewAtoms ν.val k) :
    ∃ j ≤ k, ∃ u : LabelData j, Labelled ν u ∧ ∀ i, 0 < u.2 i := by
  classical
  obtain ⟨S,hs,hm⟩ := h
  let μ := ν.val.toMeasure
  let T := S.filter fun x => μ {x} ≠ 0
  let e := T.equivFin.symm
  let u : LabelData T.card := (fun i => ((e i).val:ℝ), fun i => (μ {(e i).val}).toReal)
  have hp (i) : 0 < u.2 i :=
    ENNReal.toReal_pos (Finset.mem_filter.mp (e i).property).2 (measure_ne_top _ _)
  have hμ : μ = ∑ i, ENNReal.ofReal (u.2 i) • Measure.dirac (u.1 i).toNNReal := by
    have ht : μ = ∑ x ∈ T, μ {x} • Measure.dirac x := by
      rw [show (∑ x ∈ T, μ {x} • Measure.dirac x) =
          ∑ x ∈ S, μ {x} • Measure.dirac x from
        Finset.sum_filter_of_ne (fun x _ h hx => h (by simp [hx])),
        ← restrict_finite]
      exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hm)).symm
    rw [ht, ← T.sum_attach (fun x => μ {x} • Measure.dirac x)]
    symm
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp only [u, Real.toNNReal_coe,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : ∑ i, u.2 i = 1 := by
    have he := congrArg (fun m : Measure ℝ≥0 => m univ) hμ
    simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one] at he
    apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => (hp i).le) zero_le_one).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le), ENNReal.ofReal_one]
    exact he.symm
  exact ⟨_, (Finset.card_filter_le _ _).trans hs, u, ⟨fun i => NNReal.coe_nonneg _,
    fun i => (hp i).le, hsum, hμ⟩, hp⟩

theorem few_of_labels {u : LabelData j} (hj : j ≤ k) (hl : Labelled ν u) : FewAtoms ν.val k := by
  let S := Finset.univ.image fun i => (u.1 i).toNNReal
  have hc : S.card ≤ j := Finset.card_image_le.trans_eq (by simp)
  refine ⟨S,hc.trans hj,?_⟩
  rw [hl.2.2.2, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hm : (u.1 i).toNNReal ∈ S := Finset.mem_image_of_mem _ hi
  simp [Measure.smul_apply, hm]

/-- Only one natural number is needed to choose all four bounds. -/
def Patch (n : ℕ) (ν : AdmissibleLaw) (u : LabelData j) : Prop :=
  LabelPatch (n+1) (1/(n+1)) (sprinkleRate n) (bondThreshold - sprinkleRate n) ν u

theorem small_mass (ν : AdmissibleLaw) :
    ∀ᶠ n in atTop, ν.val (Iio (sprinkleRate n)) ≤ bondThreshold - sprinkleRate n := by
  have ht : Tendsto sprinkleRate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A := fun n => Iio (sprinkleRate n)
  have ha : Antitone A := by
    intro m n h
    exact Iio_subset_Iio (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr h) le_rfl))
  have he : (⋂ n, A n) = {0} := by
    ext x
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hne))).exists
      exact hn.not_ge (le_of_lt (hx n))
    rintro rfl n
    exact sprinkleRate_pos n
  have hμ := tendsto_measure_iInter_atTop (μ := ν.val.toMeasure)
    (fun n => (measurableSet_Iio (a:=sprinkleRate n)).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he] at hμ
  have ht' : Tendsto (fun n => ν.val (A n)) atTop (𝓝 (ν.val {0})) :=
    (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hμ
  have hh := ht'.add ht
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds ν.property.2)] with n hn
  exact le_tsub_of_add_le_right hn.le

theorem exists_patch {u : LabelData j} (hl : Labelled ν u) (hp : ∀ i, 0 < u.2 i) :
    ∃ n, Patch n ν u := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ i, u.1 i ≤ n+1 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u.1 i))]
      with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, 1 / (n+1:ℝ) ≤ u.2 i := by
    apply eventually_all.mpr
    exact fun i => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hp i))).mono
      fun _ h => h.le
  obtain ⟨n,hM,hB,hA⟩ := (hm.and (hb.and (small_mass ν))).exists
  exact ⟨n,hl,hM,hB,hA⟩

theorem few_iff :
    FewAtoms ν.val k ↔ ∃ j : ℕ, j+1 ≤ k ∧ ∃ n, ∃ u : LabelData (j+1), Patch n ν u := by
  constructor
  · intro h
    obtain ⟨j,hj,u,hl,hp⟩ := labels_of_few h
    obtain ⟨n,hn⟩ := exists_patch hl hp
    cases j with
    | zero => exact (Nat.lt_irrefl 0 (LabelPatch.nonempty hn)).elim
    | succ j => exact ⟨j,hj,n,u,hn⟩
  rintro ⟨j,hj,n,u,hn⟩
  exact few_of_labels hj hn.1

end Atoms
end ProofAtlas.FPP.Lattice

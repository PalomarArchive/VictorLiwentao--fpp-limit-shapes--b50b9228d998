module

public import ProofAtlas.FPP.Coupling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # One-sided rounding to the actual rational rows
We round the mass of each positive cell down and move all remainders
to the zero atom. This gives a one-sided coupling without imposing a
moment condition on a single edge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

namespace Rounding

abbrev Draw := ℝ≥0 × ℝ

/-- Capped lower grid index. -/
def cell (n : ℕ) (x : ℝ≥0) := min ⌊x * n⌋₊ (n^5)

theorem cell_le (n : ℕ) (x : ℝ≥0) : cell n x ≤ n^5 := min_le_right _ _

theorem cell_measurable (n : ℕ) : Measurable (cell n) := by
  apply Monotone.measurable
  intro x y h
  exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_left h _))

variable {n : ℕ}

theorem cell_round_le (hn : 0 < n) (x : ℝ≥0) :
    (cell n x : ℝ≥0) / n ≤ x := by
  rw [div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le zero_le)

theorem cell_round_error (hn : 0 < n) {x : ℝ≥0} (hx : x ≤ n^4) :
    x ≤ (cell n x : ℝ≥0) / n + 1 / n := by
  have hxn : x * n ≤ (↑(n^5) : ℝ≥0) := by
    rw [Nat.cast_pow, pow_succ]
    exact mul_le_mul_left hx _
  have hcap : ⌊x * n⌋₊ ≤ n^5 :=
    Nat.cast_le.mp ((Nat.floor_le zero_le).trans hxn)
  rw [← add_div, le_div_iff₀ (by positivity), cell, min_eq_left hcap]
  exact (Nat.lt_floor_add_one _).le

/-- Integer count retained from a cell of mass p. -/
def count (n : ℕ) (p : ℝ≥0) := ⌊p * (n : ℝ≥0)^8⌋₊

def mass (n : ℕ) (p : ℝ≥0) := (count n p : ℝ≥0) / (n : ℝ≥0)^8

def keep (n : ℕ) (p : ℝ≥0) := mass n p / p

theorem mass_le (hn : 0 < n) (p : ℝ≥0) : mass n p ≤ p := by
  rw [mass, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem mass_lost (hn : 0 < n) (p : ℝ≥0) : p - mass n p ≤ 1 / (n : ℝ≥0)^8 := by
  rw [tsub_le_iff_left, mass, ← add_div, le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

theorem keep_le (hn : 0 < n) (p : ℝ≥0) : keep n p ≤ 1 := by
  by_cases hp : p = 0
  · simp [keep,hp]
  · rw [keep, div_le_iff₀ (pos_of_ne_zero hp), one_mul]
    exact mass_le hn _

theorem mul_keep (n : ℕ) (p : ℝ≥0) : p * keep n p = mass n p := by
  by_cases hp : p = 0
  · exact (by simp [hp, mass, count])
  · exact mul_div_cancel₀ _ hp

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

theorem uniform_le {p : ℝ≥0} (hp : p ≤ 1) :
    uniform (Iic (p : ℝ)) = ↑p := by
  have h : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  rw [uniform, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, inf_eq_right.mpr h,
    Real.volume_Ioc, sub_zero, ENNReal.coe_nnreal_eq]

def source (ν : ProbabilityMeasure ℝ≥0) : Measure Draw := ν.toMeasure.prod uniform

instance (ν : ProbabilityMeasure ℝ≥0) : IsProbabilityMeasure (source ν) := by
  unfold source
  infer_instance

def original (ν : ProbabilityMeasure ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  ν {x | cell n x = i}

def retention (ν : ProbabilityMeasure ℝ≥0) (n i : ℕ) : ℝ :=
  keep n (original ν n i)

def quantize (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) (s : Draw) : ℝ≥0 :=
  if s.2 ≤ retention ν n (cell n s.1) then (cell n s.1 : ℝ≥0) / n else 0

theorem quantize_measurable (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) :
    Measurable (quantize ν n) := by
  apply Measurable.ite
  · exact measurableSet_le measurable_snd
      ((measurable_of_countable (retention ν n)).comp ((cell_measurable n).comp measurable_fst))
  · exact (measurable_of_countable (fun i : ℕ ↦ (i : ℝ≥0) / n)).comp
      ((cell_measurable n).comp measurable_fst)
  · exact measurable_const

theorem quantize_le (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n) (s : Draw) :
    quantize ν n s ≤ s.1 := by
  unfold quantize
  split
  · exact cell_round_le hn s.1
  · exact zero_le

def lost (ν : ProbabilityMeasure ℝ≥0) (n i : ℕ) : Set Draw :=
  {x | cell n x = i} ×ˢ Ioi (retention ν n i)

theorem lost_le (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n) (i : ℕ) :
    source ν (lost ν n i) ≤ ↑((1 : ℝ≥0) / (n : ℝ≥0)^8) := by
  let p := original ν n i
  have he : uniform (Ioi (retention ν n i)) = ↑(1 - keep n p) := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      retention, uniform_le (keep_le hn _), ENNReal.coe_sub, ENNReal.coe_one]
  rw [source, lost, Measure.prod_prod, he,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  change p * (1 - keep n p) ≤ _
  rw [mul_tsub, mul_one, mul_keep]
  exact mass_lost hn _

theorem overcap_le (ν : normalizedLaws) (hn : 0 < n) :
    source ν.val {s | (n : ℝ≥0)^4 < s.1} ≤ ↑((1 : ℝ≥0) / (n : ℝ≥0)^2) := by
  have h : HasLaw (Prod.fst : Draw → ℝ≥0) ν.val (source ν.val) :=
    measurePreserving_fst.hasLaw
  rw [h.measure_eq (p := fun x ↦ (n : ℝ≥0)^4 < x) measurableSet_Ioi,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe]
  exact normalized_cap_tail ν.property hn

def positiveIndices (n : ℕ) := Finset.Icc 1 (n^5)

theorem total_lost (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n) :
    source ν (⋃ i ∈ positiveIndices n, lost ν n i) ≤ ↑((1 : ℝ≥0) / (n : ℝ≥0)^2) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ lost_le ν hn i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  have hc : (positiveIndices n).card = n^5 := by simp [positiveIndices]
  rw [hc, Nat.cast_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add, one_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)

/-- (2.5), using downward mass rounding separately on every positive cell. -/
theorem quantize_bound (ν : normalizedLaws) (hn : 0 < n) :
    source ν.val {s | quantize ν.val n s + 1 / n < s.1} ≤ ↑((2 : ℝ≥0) / (n : ℝ≥0)^2) := by
  have hsub : {s | quantize ν.val n s + 1 / n < s.1} ⊆
      {s | (n : ℝ≥0)^4 < s.1} ∪ ⋃ i ∈ positiveIndices n, lost ν.val n i := by
    intro s hs
    rcases le_or_gt s.1 ((n : ℝ≥0)^4) with hcap | hcap
    · right
      have hfail : quantize ν.val n s < (cell n s.1 : ℝ≥0) / n :=
        lt_of_add_lt_add_right (lt_of_lt_of_le hs (cell_round_error hn hcap))
      have hi : cell n s.1 ≠ 0 := by
        intro he
        rw [he, Nat.cast_zero, zero_div] at hfail
        exact not_lt_of_ge zero_le hfail
      refine mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi, cell_le n s.1⟩)
        ⟨rfl, ?_⟩
      exact lt_of_not_ge fun h ↦ by simp [quantize, h] at hfail
    · exact Or.inl hcap
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add (overcap_le ν hn) (total_lost ν.val hn)).trans_eq ?_)
  rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]

/-- Law of the rounded output. -/
def row (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  ⟨Measure.map (quantize ν n) (source ν),
    ⟨by rw [Measure.map_apply (quantize_measurable ν n) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩⟩

theorem row_law (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) :
    HasLaw (quantize ν n) (row ν n) (source ν) :=
  ⟨(quantize_measurable ν n).aemeasurable, rfl⟩

theorem row_normalized (ν : normalizedLaws) (hn : 0 < n) :
    row ν.val n ∈ normalizedLaws := by
  let P := Measure.pi (fun _ : Fin 4 ↦ source ν.val)
  have h₁ : MeasurePreserving (fun s i ↦ quantize ν.val n (s i)) P
      (fourSamples (row ν.val n)) :=
    measurePreserving_pi _ (fun _ ↦ (row ν.val n).toMeasure)
      (fun _ ↦ (row_law ν.val n).measurePreserving (quantize_measurable ν.val n))
  have h₂ : MeasurePreserving (fun s i ↦ (s i).1) P (fourSamples ν.val) :=
    measurePreserving_pi _ (fun _ ↦ ν.val.toMeasure) (fun _ ↦ measurePreserving_fst)
  have hf : Measurable (fun s ↦ (↑(minFour s ^ 2) : ℝ≥0∞)) := by fun_prop
  suffices momentSq (row ν.val n) ≤ momentSq ν.val from this.trans ν.property
  unfold momentSq
  rw [← h₁.lintegral_comp hf, ← h₂.lintegral_comp hf]
  apply lintegral_mono
  intro s
  apply ENNReal.coe_le_coe.mpr
  apply pow_le_pow_left₀ zero_le
  exact le_minFour_iff.mpr fun i ↦ (minFour_le _ i).trans (quantize_le ν.val hn (s i))

theorem row_atom (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n)
    {i : ℕ} (hi : 0 < i) :
    row ν n {(i : ℝ≥0) / n} = mass n (original ν n i) := by
  have hp : 0 < (i : ℝ≥0) / n := by positivity
  have heq : quantize ν n ⁻¹' {(i : ℝ≥0) / n} =
      {x | cell n x = i} ×ˢ Iic (retention ν n i) := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq, mem_Iic]
    unfold quantize
    split
    · rename_i h
      rw [div_left_inj' (by positivity : (n : ℝ≥0) ≠ 0), Nat.cast_inj]
      exact ⟨fun hi ↦ ⟨hi, hi ▸ h⟩, And.left⟩
    · rename_i h
      exact iff_of_false (ne_of_lt hp) (fun hs ↦ h (hs.1.symm ▸ hs.2))
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← (row_law ν n).map_eq,
    Measure.map_apply (quantize_measurable ν n) (measurableSet_singleton _), heq,
    source, Measure.prod_prod, retention, uniform_le (keep_le hn _),
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.coe_mul]
  exact congrArg _ (mul_keep n (original ν n i))

/-- Set of permitted atom locations. -/
def mesh (n : ℕ) : Set ℝ≥0 :=
  ⋃ i ∈ Finset.Icc 0 (n^5), {(i : ℝ≥0) / n}

theorem mesh_measurable (n : ℕ) : MeasurableSet (mesh n) :=
  (Finset.finite_toSet _).measurableSet_biUnion fun _ _ ↦ measurableSet_singleton _

theorem row_support (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) :
    (row ν n).toMeasure (mesh n) = 1 := by
  rw [← (row_law ν n).map_eq, Measure.map_apply (quantize_measurable ν n) (mesh_measurable _)]
  suffices h : quantize ν n ⁻¹' mesh n = univ by rw [h, measure_univ]
  ext s
  simp only [mem_preimage, mem_univ, iff_true]
  unfold quantize
  split
  · exact mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le _, cell_le n s.1⟩) rfl
  · exact mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.le_refl 0, Nat.zero_le _⟩) (by simp)

theorem row_sum (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n) :
    ∑ i ∈ Finset.Icc 0 (n^5), row ν n {(i : ℝ≥0) / n} = 1 := by
  apply ENNReal.coe_injective
  rw [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one, ← row_support ν n]
  simp_rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  unfold mesh
  apply (measure_biUnion_finset _ (fun _ _ ↦ measurableSet_singleton _)).symm
  intro i _ j _ hij
  simp only [Function.onFun, disjoint_singleton]
  rw [ne_eq, div_left_inj' (by positivity : (n : ℝ≥0) ≠ 0)]
  exact_mod_cast hij


theorem row_zero (ν : ProbabilityMeasure ℝ≥0) (hn : 0 < n) :
    ∃ k : ℕ, row ν n {0} = (k : ℝ≥0) / (n : ℝ≥0)^8 := by
  let S := Finset.Ioc 0 (n^5)
  let K := ∑ i ∈ S, count n (original ν n i)
  have hs : row ν n {0} + ∑ i ∈ S, row ν n {(i : ℝ≥0)/n} = 1 := by
    have h := row_sum ν hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩),
      Finset.Icc_erase_left, Nat.cast_zero, zero_div] at h
    exact h
  have hpos : (∑ i ∈ S, row ν n {(i : ℝ≥0) / n}) = (K : ℝ≥0) / (n : ℝ≥0)^8 := by
    unfold K
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ row_atom ν hn (Finset.mem_Ioc.mp hi).1
  refine ⟨n^8 - K, ?_⟩
  rw [eq_tsub_of_add_eq hs, hpos, Nat.cast_tsub, Nat.cast_pow, tsub_div, div_self (by positivity)]

/-- Entries of a rational row at level n. The normalization constraint is
already included in the type of π. -/
def IsRow (n : ℕ) (π : normalizedLaws) : Prop :=
  π.val.toMeasure (mesh n) = 1 ∧
  ∀ i : ℕ, i ≤ n^5 → ∃ k : ℕ, π.val {(i : ℝ≥0)/n} = (k : ℝ≥0)/(n : ℝ≥0)^8

def chosen (ν : normalizedLaws) (hn : 0 < n) : normalizedLaws :=
  ⟨row ν.val n, row_normalized ν hn⟩

theorem chosen_isRow (ν : normalizedLaws) (hn : 0 < n) :
    IsRow n (chosen ν hn) := by
  refine ⟨row_support _ _, ?_⟩
  rintro (_ | i) _
  · simpa only [chosen, Nat.cast_zero, zero_div] using row_zero ν.val hn
  · exact ⟨_, row_atom ν.val hn (Nat.succ_pos i)⟩

/-- A single row works for all directions simultaneously, as in (2.7). -/
theorem exists_covering_row (ν : normalizedLaws) (hn : 0 < n) :
    ∃ π, IsRow n π ∧ ∀ x : Direction,
      planeTime π x.val ≤ planeTime ν x.val ∧ planeTime ν x.val ≤ upper π x n := by
  refine ⟨chosen ν hn, chosen_isRow ν hn, ?_⟩
  exact coupled_bracket measurable_fst (quantize_measurable ν.val n)
    measurePreserving_fst.hasLaw (row_law ν.val n) hn
    (Eventually.of_forall (quantize_le ν.val hn)) (quantize_bound ν hn)




/-- Finite table of integer multiplicities. -/
def rowCounts (π : normalizedLaws) (n : ℕ) (i : Fin (n^5+1)) : Fin (n^8+1) :=
  ⟨count n (π.val {(i.val : ℝ≥0)/n}), Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    rw [Nat.cast_pow]
    exact mul_le_of_le_one_left zero_le (π.val.apply_le_one _)))⟩

theorem rowCounts_spec {π : normalizedLaws} (hn : 0 < n) (hπ : IsRow n π)
    (i : Fin (n^5+1)) :
    π.val {(i.val : ℝ≥0)/n} = ((rowCounts π n i).val : ℝ≥0) / (n : ℝ≥0)^8 := by
  obtain ⟨k,hk⟩ := hπ.2 _ (Nat.le_of_lt_succ i.isLt)
  unfold rowCounts count
  simp only [hk, div_mul_cancel₀ _ (by positivity : (n : ℝ≥0)^8 ≠ 0), Nat.floor_natCast]

theorem row_measure {π : normalizedLaws} (hn : 0 < n) (hπ : IsRow n π)
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    π.val.toMeasure s = ∑ i ∈ Finset.Icc 0 (n^5), π.val.toMeasure (s ∩ {(i : ℝ≥0)/n}) := by
  have hdis : (↑(Finset.Icc 0 (n^5)) : Set ℕ).PairwiseDisjoint
      (fun i ↦ ({(i : ℝ≥0)/n} : Set ℝ≥0)) := by
    intro i _ j _ hij
    simp only [Function.onFun, disjoint_singleton, ne_eq, div_left_inj' (by positivity : (n : ℝ≥0) ≠ 0)]
    exact_mod_cast hij
  have heq : π.val.toMeasure.restrict (mesh n) = π.val.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      ((prob_compl_eq_zero_iff (mesh_measurable n)).mpr hπ.1))
  conv => lhs; rw [← heq, Measure.restrict_apply hs, mesh, inter_iUnion₂]
  exact measure_biUnion_finset (hdis.mono (fun _ ↦ inter_subset_right))
    (fun _ _ ↦ hs.inter (measurableSet_singleton _))

theorem rows_finite (hn : 0 < n) : {π | IsRow n π}.Finite := by
  apply Finite.of_injective (fun π : {π // IsRow n π} ↦ rowCounts π.val n)
  intro π ρ heq
  apply Subtype.ext
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  rw [row_measure hn π.property hs, row_measure hn ρ.property hs]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (i : ℝ≥0) / n ∈ s
  · rw [inter_singleton_of_mem h, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    let j : Fin (n^5+1) := ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩
    have hh : rowCounts π.val n j = rowCounts ρ.val n j := congrFun heq j
    exact congrArg ENNReal.ofNNReal ((rowCounts_spec hn π.property j).trans
      ((congrArg (fun a : Fin (n^8+1) ↦ (a.val : ℝ≥0)/(n : ℝ≥0)^8) hh).trans
        (rowCounts_spec hn ρ.property j).symm))
  · rw [inter_singleton_eq_empty.mpr h, measure_empty, measure_empty]

end Rounding

end ProofAtlas.FPP.Lattice

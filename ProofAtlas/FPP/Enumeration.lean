module

public import ProofAtlas.FPP.Rounding

/-! # Effective enumeration of normalized rational rows

The finite search over the integer multiplicities is executable. A rational
four-fold sum tests the moment bound, and the output is in bijection with
the specified probability laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
namespace Rounding

abbrev Index (n : ℕ) := Fin (n^5 + 1)
abbrev Counts (n : ℕ) := Index n → Fin (n^8 + 1)

variable {n : ℕ}

def value (i : Index n) : ℚ := (i.val : ℚ) / n

def weight (c : Counts n) (i : Index n) : ℚ := ((c i).val : ℚ) / (n : ℚ)^8

def minValue (s : Fin 4 → Index n) : ℚ :=
  min (min (value (s 0)) (value (s 1))) (min (value (s 2)) (value (s 3)))

def fourMoment (c : Counts n) : ℚ :=
  ∑ s : Fin 4 → Index n, minValue s ^ 2 * ∏ j, weight c (s j)

/-- Finite search using only integer and rational arithmetic. -/
def enumerate (n : ℕ) : Finset (Counts n) :=
  Finset.univ.filter (fun c : Counts n ↦ (∑ i, (c i).val) = n^8 ∧ fourMoment c ≤ 1)

theorem mem_enumerate (c : Counts n) :
    c ∈ enumerate n ↔ (∑ i, (c i).val) = n^8 ∧ fourMoment c ≤ 1 := by
  simp [enumerate]

noncomputable section

def atom (i : Index n) : ℝ≥0 := (i.val : ℝ≥0)/n
def coeff (c : Counts n) (i : Index n) : ℝ≥0 := ((c i).val : ℝ≥0) / (n : ℝ≥0)^8

def atomic (c : Counts n) : Measure ℝ≥0 :=
  ∑ i, (coeff c i : ℝ≥0∞) • Measure.dirac (atom i)

theorem atom_injective (hn : 0 < n) : Function.Injective (@atom n) := by
  intro i j hij
  unfold atom at hij
  rw [div_left_inj' (by positivity : (n : ℝ≥0) ≠ 0)] at hij
  exact Fin.ext (Nat.cast_injective hij)

theorem atom_mem (i : Index n) : atom i ∈ mesh n :=
  mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩) rfl

theorem atomic_singleton (hn : 0 < n) (c : Counts n) (i : Index n) :
    atomic c {atom i} = coeff c i := by
  unfold atomic
  rw [Measure.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
  · intro j _ h
    have hne : atom j ∉ ({atom i} : Set ℝ≥0) := fun he ↦ h (atom_injective hn he)
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem hne, smul_zero]
  · simp


theorem atomic_univ (c : Counts n) :
    atomic c univ = ↑(∑ i, coeff c i) := by
  simp [atomic, Measure.finsetSum_apply, Measure.smul_apply, ENNReal.ofNNReal_finsetSum]

theorem atomic_mesh (c : Counts n) : atomic c (mesh n) = atomic c univ := by
  simp [atomic, Measure.finsetSum_apply, Measure.smul_apply,
    atom_mem, mesh_measurable]

theorem atomic_probability (hn : 0 < n) (c : Counts n) :
    atomic c univ = 1 ↔ (∑ i, (c i).val) = n^8 := by
  rw [atomic_univ, ENNReal.coe_eq_one]
  unfold coeff
  rw [← Finset.sum_div, div_eq_iff (by positivity : (n : ℝ≥0)^8 ≠ 0), one_mul]
  norm_cast

theorem atomic_rowCounts (hn : 0 < n) {π : normalizedLaws} (hπ : IsRow n π) :
    atomic (rowCounts π n) = π.val.toMeasure := by
  ext s hs
  rw [row_measure hn hπ hs, atomic, Measure.finsetSum_apply]
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_Icc.mpr
    ⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
  · intro j hj
    exact ⟨⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  intro i _
  change _ = π.val.toMeasure (s ∩ {atom i})
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h : atom i ∈ s
  · rw [inter_singleton_of_mem h, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      Set.indicator_of_mem h, Pi.one_apply, mul_one]
    exact congrArg ENNReal.ofNNReal (rowCounts_spec hn hπ i).symm
  · rw [inter_singleton_eq_empty.mpr h, measure_empty, Set.indicator_of_notMem h, mul_zero]


/-- Exact law of arbitrary finite labelled edge assignments. -/
theorem atomic_integral {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 0 < n) {c : Counts n}
    {ρ : ProbabilityMeasure ℝ≥0} (hρ : atomic c = ρ.toMeasure)
    (f : (ι → ℝ≥0) → ℝ≥0) :
    (∫⁻ w, ↑(f w) ∂Measure.pi (fun _ : ι ↦ ρ.toMeasure)) =
    ↑(∑ s : ι → Index n, f (atom ∘ s) * ∏ j, coeff c (s j)) := by
  let μ := Measure.pi (fun _ : ι ↦ ρ.toMeasure)
  let emb : (ι → Index n) ↪ (ι → ℝ≥0) :=
    ⟨fun s ↦ atom ∘ s, fun _ _ h ↦ funext fun i ↦ atom_injective hn (congrFun h i)⟩
  let S := Finset.univ.map emb
  have hS : (S : Set (ι → ℝ≥0)) = Set.pi univ (fun _ ↦ mesh n) := by
    ext w
    constructor
    · intro hw
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hw
      exact fun i _ ↦ atom_mem (s i)
    · intro hw
      have h (i : ι) : ∃ j : Index n, atom j = w i := by
        obtain ⟨j, hj, hji⟩ := mem_iUnion₂.mp (hw i (mem_univ _))
        exact ⟨⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2⟩, (mem_singleton_iff.mp hji).symm⟩
      choose s hs using h
      exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, funext hs⟩
  have hm : ρ.toMeasure (mesh n) = 1 := by rw [← hρ, atomic_mesh, hρ, measure_univ]
  have hs : μ (S : Set (ι → ℝ≥0)) = 1 := by
    rw [hS, Measure.pi_pi]
    simp only [hm, Finset.prod_const_one]
  have he : μ.restrict (S : Set (ι → ℝ≥0)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      ((prob_compl_eq_zero_iff S.finite_toSet.measurableSet).mpr hs))
  change (∫⁻ w, ↑(f w) ∂μ) = _
  rw [← he, lintegral_finset, ENNReal.ofNNReal_finsetSum, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd, show μ {emb s} = _ from
    Measure.pi_singleton _ _]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hρ]; exact atomic_singleton hn c (s i)

theorem atomic_moment {c : Counts n} {ρ : ProbabilityMeasure ℝ≥0}
    (hn : 0 < n) (hρ : atomic c = ρ.toMeasure) :
    ρ ∈ normalizedLaws ↔ fourMoment c ≤ 1 := by
  change (∫⁻ t, ↑(minFour t ^ 2) ∂Measure.pi (fun _ : Fin 4 ↦ ρ.toMeasure)) ≤ 1 ↔ _
  rw [atomic_integral hn hρ (fun w ↦ minFour w ^ 2), ENNReal.coe_le_one_iff]
  rw [← NNReal.coe_le_coe, ← Rat.cast_le (K := ℝ), fourMoment, Rat.cast_sum,
    NNReal.coe_sum, Rat.cast_one, NNReal.coe_one]
  apply iff_of_eq
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [value, minValue, minFour, atom, weight, coeff]

/-- Interpret an accepted multiplicity vector as a law on the real time axis. -/
def decode (hn : 0 < n) (c : {c // c ∈ enumerate n}) : normalizedLaws :=
  let ρ : ProbabilityMeasure ℝ≥0 :=
    ⟨atomic c.val, ⟨(atomic_probability hn _).mpr ((mem_enumerate _).mp c.property).1⟩⟩
  ⟨ρ, (atomic_moment (ρ := ρ) (c := c.val) hn rfl).mpr ((mem_enumerate _).mp c.property).2⟩

theorem decode_measure (hn : 0 < n) (c : {c // c ∈ enumerate n}) :
    (decode hn c).val.toMeasure = atomic c.val := rfl

theorem decode_isRow (hn : 0 < n) (c : {c // c ∈ enumerate n}) :
    IsRow n (decode hn c) := by
  constructor
  · rw [decode_measure, atomic_mesh, ← decode_measure hn c, measure_univ]
  · intro j hj
    let i : Index n := ⟨j, Nat.lt_succ_of_le hj⟩
    refine ⟨(c.val i).val, ENNReal.coe_injective ?_⟩
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, decode_measure]
    exact atomic_singleton hn c.val i

theorem rowCounts_mem (hn : 0 < n) {π : normalizedLaws} (hπ : IsRow n π) :
    rowCounts π n ∈ enumerate n := by
  apply (mem_enumerate _).mpr
  have h := atomic_rowCounts hn hπ
  exact ⟨(atomic_probability hn _).mp (h.symm ▸ measure_univ),
    (atomic_moment hn h).mp π.property⟩

theorem rowCounts_decode (hn : 0 < n) (c : {c // c ∈ enumerate n}) :
    rowCounts (decode hn c) n = c.val := by
  funext i
  have h := rowCounts_spec hn (decode_isRow hn c) i
  have ha : (decode hn c).val {atom i} = coeff c.val i := by
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, decode_measure]
    exact atomic_singleton hn _ _
  change (decode hn c).val {atom i} = _ at h
  rw [ha, coeff, div_left_inj' (by positivity : (n : ℝ≥0)^8 ≠ 0)] at h
  exact Fin.ext (Nat.cast_injective h.symm)

/-- Exact finite enumeration, with no duplicate laws. -/
def rowEquiv (hn : 0 < n) : {c // c ∈ enumerate n} ≃ {π // IsRow n π} where
  toFun c := ⟨decode hn c, decode_isRow hn c⟩
  invFun π := ⟨rowCounts π.val n, rowCounts_mem hn π.property⟩
  left_inv c := Subtype.ext (rowCounts_decode hn c)
  right_inv π := Subtype.ext (Subtype.ext (ProbabilityMeasure.toMeasure_injective
    (atomic_rowCounts hn π.property)))

end
end Rounding

end ProofAtlas.FPP.Lattice

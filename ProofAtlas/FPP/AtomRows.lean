module

public import ProofAtlas.FPP.CompactAtoms
public import ProofAtlas.FPP.Computed

/-! # Selecting finite rows for bounded k-atom laws

Downward rounding can create one extra site at zero. We leave this
exceptional atom in the row and record that its mass is small if zero is
absent from the k nominated sites. This permits the same row to bracket a
genuine k-atom law in the reverse direction.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Atoms
open Rounding

variable {n k : ℕ}

def Accepts (k : ℕ) (c : Counts n) : Prop :=
  ∃ a : Fin k → Index n,
    (∀ i, (a i).val ≤ n) ∧
    (∀ j, j ≠ 0 → (∀ i, j ≠ a i) → (c j).val = 0) ∧
    ((∀ i, a i ≠ 0) → weight c 0 ≤ 1 / (n : ℚ)^2)

instance (k : ℕ) (c : Counts n) : Decidable (Accepts k c) := by
  unfold Accepts
  infer_instance

def atomRows (k n : ℕ) := (enumerate n).filter (Accepts k)

noncomputable section

theorem zero_mass (hn : 0 < n) {π : normalizedLaws} {c : Counts n}
    (he : atomic c = π.val.toMeasure) :
    (weight c 0 ≤ 1/(n : ℚ)^2) ↔ π.val.toMeasure {0} ≤ ↑((1 : ℝ≥0)/(n : ℝ≥0)^2) := by
  have hh : atom (0 : Index n) = 0 := by simp [atom]
  rw [← he, ← hh, atomic_singleton hn, ENNReal.coe_le_coe]
  unfold weight coeff
  rw [← NNReal.coe_le_coe, ← Rat.cast_le (K := ℝ)]
  simp

theorem chosen_accepts (hn : 0 < n) {π : normalizedLaws} {y : Fin k → Iic (1 : ℝ≥0)}
    (hy : (y,π) ∈ incidence k) :
    Accepts k (rowCounts (chosen π hn) n) := by
  let a : Fin k → Index n := fun i =>
    ⟨Rounding.cell n (y i).val,Nat.lt_succ_of_le (cell_le _ _)⟩
  let c := rowCounts (chosen π hn) n
  have hπ : atomic c = (chosen π hn).val.toMeasure :=
    atomic_rowCounts hn (chosen_isRow π hn)
  have ha : ∀ᵐ s ∂(source π.val), ∃ i, Rounding.cell n s.1 = (a i).val := by
    have hh : ∀ᵐ s ∂(source π.val), ∃ i, s.1 = (y i).val :=
      measurePreserving_fst.quasiMeasurePreserving.ae hy
    filter_upwards [hh] with s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,congrArg (Rounding.cell n) hi⟩
  refine ⟨a, fun i => ?_, fun j hj hj' => ?_, fun h => ?_⟩
  · exact (min_le_left _ _).trans (Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_right (show (y i).val ≤ 1 from (y i).property) (show 0 ≤ (n : ℝ≥0) from zero_le)))
  · have he : (chosen π hn).val.toMeasure {atom j} = 0 := by
      change (source π.val).map (quantize π.val n) {atom j} = 0
      rw [Measure.map_apply (quantize_measurable _ _) (measurableSet_singleton _)]
      rw [← compl_compl (quantize π.val n ⁻¹' {atom j}), ← mem_ae_iff]
      change ∀ᵐ s ∂source π.val, s ∉ quantize π.val n ⁻¹' {atom j}
      filter_upwards [ha] with s hs
      obtain ⟨i,hi⟩ := hs
      change quantize π.val n s ≠ atom j
      unfold quantize
      split
      · rw [hi]
        exact (atom_injective hn).ne (Ne.symm (hj' i))
      · simpa [atom] using (atom_injective hn).ne (Ne.symm hj)
    rw [← hπ, atomic_singleton hn, ENNReal.coe_eq_zero, coeff,
      div_eq_zero_iff] at he
    exact Nat.cast_eq_zero.mp (he.resolve_right (by positivity))
  · apply (zero_mass hn hπ).mpr
    change (source π.val).map (quantize π.val n) {0} ≤ _
    rw [Measure.map_apply (quantize_measurable _ _) (measurableSet_singleton _)]
    refine (measure_mono_ae ?_).trans (total_lost π.val hn)
    filter_upwards [ha] with s hs
    obtain ⟨i,hi⟩ := hs
    have hp : 0 < Rounding.cell n s.1 := by
      rw [hi]
      exact Nat.pos_of_ne_zero fun he => h i (Fin.ext he)
    intro hs
    refine mem_biUnion (Finset.mem_Icc.mpr ⟨hp,cell_le _ _⟩) ⟨rfl,?_⟩
    apply lt_of_not_ge
    intro hge
    change quantize π.val n s = 0 at hs
    rw [quantize, ite_eq_left hge] at hs
    exact (by positivity : (0 : ℝ≥0) < (Rounding.cell n s.1 : ℝ≥0)/n).ne' hs




def Brackets (π ρ : normalizedLaws) (n : ℕ) : Prop := ∀ x : Direction,
  planeTime π x.val ≤ planeTime ρ x.val ∧ planeTime ρ x.val ≤ upper π x n

theorem choose_atomRow (hn : 0 < n) {π : normalizedLaws} {y : Fin k → Iic (1 : ℝ≥0)}
    (hy : (y,π) ∈ incidence k) :
    ∃ c : {c // c ∈ enumerate n}, c.val ∈ atomRows k n ∧ Brackets (decode hn c) π n := by
  let r := (⟨chosen π hn,chosen_isRow π hn⟩ : {ρ // IsRow n ρ})
  let c := (rowEquiv hn).symm r
  refine ⟨c,Finset.mem_filter.mpr ⟨c.property,chosen_accepts hn hy⟩,?_⟩
  change Brackets ((rowEquiv hn) ((rowEquiv hn).symm r)).val π n
  rw [Equiv.apply_symm_apply]
  exact coupled_bracket measurable_fst (quantize_measurable π.val n)
    measurePreserving_fst.hasLaw (row_law π.val n) hn
    (Eventually.of_forall (quantize_le π.val hn)) (quantize_bound π hn)

end
end ProofAtlas.FPP.Lattice.Atoms

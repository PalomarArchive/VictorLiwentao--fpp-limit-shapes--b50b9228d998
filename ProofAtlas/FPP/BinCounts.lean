module

public import ProofAtlas.FPP.RationalEval
public import ProofAtlas.FPP.Constant

/-!
# Exact table rows for equiprobable lists on a rational grid

Consecutive intervals of length 1/n in the uniform variable give n
equally weighted entries. An entry with numerator i represents i/(2n)
at level 2n and contributes 2(2n)^7 copies to the table counts.
-/

@[expose] public section
namespace ProofAtlas.FPP.Lattice.Bins
open MeasureTheory Set Rounding
open scoped NNReal ENNReal

variable {n : ℕ}

def freq (f : ℕ → Index (2*n)) (i : Index (2*n)) : ℕ :=
  ((Finset.range n).filter (fun k => f k = i)).card

theorem freq_le (f : ℕ → Index (2*n)) (i : Index (2*n)) : freq f i ≤ n :=
  (Finset.card_filter_le ..).trans_eq (Finset.card_range n)

def counts (n : ℕ) (f : ℕ → Index (2*n)) : Counts (2*n) := fun i =>
  ⟨freq f i * (2*(2*n)^7), Nat.lt_succ_of_le (by
    apply le_trans (Nat.mul_le_mul_right _ (freq_le f i))
    exact le_of_eq (by ring))⟩

noncomputable section

theorem coeff_counts (hn : 0 < n) (f : ℕ → Index (2*n)) (i : Index (2*n)) :
    (coeff (counts n f) i : ℝ≥0∞) =
      ∑ k ∈ Finset.range n, if f k = i then ((n:ℝ≥0∞)⁻¹) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.coe_natCast, ← ENNReal.coe_natCast n, ← ENNReal.coe_inv (by positivity : (n:ℝ≥0) ≠ 0),
    ← ENNReal.coe_mul]
  apply congrArg ENNReal.ofNNReal
  apply NNReal.eq
  simp only [coeff, counts, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_mul, NNReal.coe_inv, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  unfold freq
  field_simp

open scoped Classical

theorem atomic_apply (hn : 0 < n) (f : ℕ → Index (2*n)) (S : Set ℝ≥0) (hs : MeasurableSet S) :
    atomic (counts n f) S =
      ∑ k ∈ Finset.range n, if atom (f k) ∈ S then ((n:ℝ≥0∞)⁻¹) else 0 := by
  classical
  simp only [atomic,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,coeff_counts hn,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single (f k)]
  · by_cases h : atom (f k) ∈ S <;> simp [Measure.dirac_apply' _ hs,h]
  · intro i _ hne
    simp [Ne.symm hne]
  · simp

def part (n k : ℕ) : Set ℝ := Ioc (k/(n:ℝ)) ((k+1)/(n:ℝ))

theorem part_volume (hn : 0 < n) (k : ℕ) :
    volume (part n k) = ((n:ℝ≥0∞)⁻¹) := by
  rw [part,Real.volume_Ioc, ← sub_div,add_sub_cancel_left,one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

theorem atomic_map (hn : 0 < n) (f : ℕ → Index (2*n)) {Y : ℝ → ℝ≥0} (hY : Measurable Y)
    (hf : ∀ k < n, ∀ t ∈ part n k, Y t = atom (f k)) :
    atomic (counts n f) = Rounding.uniform.map Y := by
  classical
  ext S hs
  rw [atomic_apply hn f S hs, Measure.map_apply hY hs, Rounding.uniform,
    Measure.restrict_apply (hs.preimage hY)]
  let A := Y ⁻¹' S
  have hv (k : ℕ) (hk : k < n) :
      volume (A ∩ part n k) = if atom (f k) ∈ S then (n:ℝ≥0∞)⁻¹ else 0 := by
    by_cases hm : atom (f k) ∈ S
    · have he : part n k ⊆ A := fun t ht => show Y t ∈ S by rw [hf k hk t ht]; exact hm
      rw [inter_eq_right.mpr he,part_volume hn,ite_eq_left hm]
    have he : A ∩ part n k = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht,ht'⟩
      exact hm ((hf k hk t ht') ▸ (show Y t ∈ S from ht))
    rw [he,measure_empty,ite_eq_right hm]
  have hh (m : ℕ) (hm : m ≤ n) :
      volume (A ∩ Ioc 0 (m/(n:ℝ))) =
        ∑ k ∈ Finset.range m, if atom (f k) ∈ S then (n:ℝ≥0∞)⁻¹ else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : m/(n:ℝ) ≤ (m+1)/(n:ℝ) :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      rw [Nat.cast_succ,← Ioc_union_Ioc_eq_Ioc (by positivity) hle,inter_union_distrib_left,
        measure_union ((Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right)
          ((hs.preimage hY).inter measurableSet_Ioc),ih (by omega),Finset.sum_range_succ]
      exact congrArg _ (hv m hm)
  simpa [A,div_self (by positivity : (n:ℝ) ≠ 0)] using (hh n le_rfl).symm

theorem mem_of_atomic (hn : 0 < n) {c : Counts n} {ρ : ProbabilityMeasure ℝ≥0}
    (h : atomic c = ρ.toMeasure) (hb : ∀ᵐ y ∂ρ.toMeasure, y ≤ 1) :
    c ∈ enumerate n := by
  rw [mem_enumerate]
  exact ⟨(atomic_probability hn _).mp (h.symm ▸ measure_univ (μ:=ρ.toMeasure)),
    (atomic_moment hn h).mp ((momentSq_bounded hb).trans_eq (by simp))⟩

end
end ProofAtlas.FPP.Lattice.Bins

module

public import ProofAtlas.FPP.TruncatedFit

/-! # A finite law matching the fitted data on any prefix and on the diagonal -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation.Samples

variable (S : Samples unit) {ε : ℝ} (T : Scales S.response ε)
    {m : ℕ} {b : Fin m → ℝ}

private theorem flag_cut (m : ℕ) (t : ℝ) :
    ∃ k ∈ Finset.range (m+1), ∀ i : Fin m, S.flag i t = if k ≤ i.val then 1 else 0 := by
  let I := Finset.univ.filter (fun i : Fin m ↦ 0 < S.flag i t)
  by_cases h : I.Nonempty
  · let j := I.min' h
    have hj : 0 < S.flag j t := (Finset.mem_filter.mp (I.min'_mem h)).2
    have ht : t ∈ Ioc (S.p j : ℝ) (unit.p : ℝ) := by
      by_contra hh
      simp [flag,hh] at hj
    refine ⟨j, Finset.mem_range.mpr (by omega), fun i ↦ ?_⟩
    split
    · rename_i hji
      exact S.flag_one i ((NNReal.coe_le_coe.mpr (S.cut_anti.antitone
        (show j ≤ i from hji))).trans_lt ht.1) ht.2
    · rename_i hji
      apply le_antisymm _ (S.flag_bound i t).1
      exact le_of_not_gt fun hi ↦ hji (show j ≤ i from I.min'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))
  refine ⟨m,Finset.mem_range.mpr (by omega),fun i ↦ ?_⟩
  rw [ite_eq_right (not_le.mpr i.isLt)]
  apply le_antisymm _ (S.flag_bound i t).1
  exact le_of_not_gt fun hi ↦ h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

theorem short_few (hb : b ∈ enlargedCube (Fin m)) :
    FewAtoms (edgeLaw (S.short T b)).val (m+1) := by
  let f (k : ℕ) := (1 + ∑ i : Fin m, T.τ i*b i*(if k ≤ i.val then (1:ℝ) else 0)).toNNReal
  let B := (Finset.range (m+1)).image f
  refine ⟨B,Finset.card_image_le.trans_eq (Finset.card_range _),mem_ae_iff.mp ?_⟩
  apply ((S.short_bounded T hb).law.ae_iff (measurableSet_setOfPred.mp B.measurableSet)).mp
  refine ae_of_all _ fun t ↦ ?_
  obtain ⟨k,hk,he⟩ := S.flag_cut m t
  refine Finset.mem_image.mpr ⟨k,hk,?_⟩
  simp only [short,layer,show unit.X t = 1 from rfl,zero_mul,add_zero]
  unfold f
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [he]

theorem short_diagonal (hb : b ∈ enlargedCube (Fin m)) :
    sample (S.short T b) 0 = 1 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply (S.short_bounded T hb).contact_of_initial h0
  intro t ht
  have he (i : ℕ) : S.flag i t = 0 := S.flag_zero _
    (ht.trans (NNReal.coe_le_coe.mpr ((contactThreshold_mono h0
      (S.mem (i+1)) (S.mem _).1).trans (S.lower i))))
  simp [short,layer,he,show unit.X t = 1 from rfl]

theorem short_window (hb : b ∈ enlargedCube (Fin m)) : Window (edgeLaw (S.short T b)) ε := by
  have hu (t : ℝ) : S.short T b t ≤ 1+ε :=
    (S.short_le T hb t).trans (add_le_add_right (lt_min_iff.mp T.total).2.le _)
  have hp : 0 ≤ 1+ε := (S.short_bounded T hb).nonneg 0 |>.trans (hu 0)
  filter_upwards [(S.short_bounded T hb).support hu] with x hx
  exact ⟨by exact_mod_cast hx.1,(NNReal.coe_le_coe.mpr hx.2).trans_eq (Real.coe_toNNReal _ hp)⟩

theorem match_prefix (y : Data T.lo T.hi) (m : ℕ) :
    ∃ ν : AdmissibleLaw, FewAtoms ν.val (m+1) ∧ Window ν ε ∧
      lawTime ν (diamondPoint 0) = 1 ∧
      ∀ i < m, lawTime ν (diamondPoint (S.s i)) = (y i).val := by
  obtain ⟨b,hb,he⟩ := S.short_fit T y m
  exact ⟨edgeLaw (S.short T b), S.short_few T (cube_le hb), S.short_window T (cube_le hb),
    S.short_diagonal T (cube_le hb), fun i hi ↦ he ⟨i,hi⟩⟩

end ProofAtlas.FPP.Interpolation.Samples

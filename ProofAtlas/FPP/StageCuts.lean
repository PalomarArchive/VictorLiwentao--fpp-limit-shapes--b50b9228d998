module

public import ProofAtlas.FPP.StageApprox
public import ProofAtlas.FPP.ThresholdAxis
public import ProofAtlas.FPP.Endpoint
public import ProofAtlas.FPP.Sprinkling

/-! # Rational cuts and rational interpolation directions inside an atom -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

theorem threshold_reserve : (contactThreshold 0 : ℝ) ≤ reserve := by
  let a : ℝ := 1 - 2/(2^20:ℝ)
  have ha : a ∈ Icc (0:ℝ) 1 := by norm_num [a]
  have he := (twoPoint_contact_iff ha _).mp Oriented.example_near_axis_contact
  have hu := NNReal.coe_le_coe.mpr ((contactThreshold_mono ⟨le_rfl,zero_le_one⟩ ha ha.1).trans he)
  rw [NNReal.coe_sub (pow_le_one₀ zero_le (by norm_num))] at hu
  simpa [reserve] using hu

private theorem descending {a b : ℝ} (hab : a < b) :
    ∃ v : ℕ → ℚ, StrictAnti (fun i => (v i:ℝ)) ∧ ∀ i, (v i:ℝ) ∈ Ioo a b := by
  obtain ⟨q,ha,hq⟩ := exists_rat_btwn hab
  obtain ⟨r,hr,hb⟩ := exists_rat_btwn hq
  obtain ⟨v,_,hv,_,hm,_⟩ := exists_seq_strictAnti_strictMono_tendsto (Rat.cast_lt.mp hr)
  exact ⟨v,fun i j hij => Rat.cast_lt.mpr (hv hij),fun i =>
    ⟨ha.trans (Rat.cast_lt.mpr (hm i).1),(Rat.cast_lt.mpr (hm i).2).trans hb⟩⟩

private theorem rational_slopes (hc : ContinuousOn contactThreshold (Icc (0:ℝ) 1))
    {l u : ℚ} (hl : reserve ≤ l) (hu : u ≤ 1) (hlt : l < u) :
    ∃ v : ℕ → ℚ, StrictAnti (fun i => (v i:ℝ)) ∧
      ∀ i, (v i:ℝ) ∈ Icc (0:ℝ) 1 ∧
        (contactThreshold (v i):ℝ) ∈ Ioo (l:ℝ) (u:ℝ) := by
  have hc' : ContinuousOn (fun t => (contactThreshold t : ℝ)) (Icc (0:ℝ) 1) :=
    NNReal.continuous_coe.comp_continuousOn hc
  have h := intermediate_value_Icc zero_le_one hc'
  have h₁ := threshold_reserve.trans (Rat.cast_le.mpr hl)
  have h₂ : (u:ℝ) ≤ contactThreshold 1 := by
    rw [contactThreshold_one,NNReal.coe_one]
    simpa using (Rat.cast_le (K := ℝ)).mpr hu
  obtain ⟨a,ha,hea⟩ := h ⟨h₁,(Rat.cast_le.mpr hlt.le).trans h₂⟩
  obtain ⟨b,hb,heb⟩ := h ⟨h₁.trans (Rat.cast_le.mpr hlt.le),h₂⟩
  dsimp only at hea heb
  have hab : a < b := by
    by_contra! hh
    have he := NNReal.coe_le_coe.mpr (contactThreshold_mono hb ha hh)
    rw [hea,heb] at he
    exact hlt.not_ge (Rat.cast_le.mp he)
  obtain ⟨v,hv,hm⟩ := descending hab
  refine ⟨v,hv,fun i => ?_⟩
  have hi : (v i:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨ha.1.trans (hm i).1.le,(hm i).2.le.trans hb.2⟩
  refine ⟨hi,?_⟩
  rw [← hea,← heb]
  exact ⟨NNReal.coe_lt_coe.mpr (contactThreshold_strict ha hi (hm i).1),
    NNReal.coe_lt_coe.mpr (contactThreshold_strict hi hb (hm i).2)⟩

theorem partition_exists
    {P : Code} (h : valid P 1) {l : ℚ} (hl : reserve ≤ l) (hu : l < cut P 1) :
    ∃ (S : Samples (initial h)) (v u : ℕ → ℚ),
      (∀ j, S.s j = (v j:ℝ)) ∧ Partition S u l := by
  obtain ⟨v,hv,hm⟩ := rational_slopes contactThreshold_lipschitz.continuousOn hl (bounds h).2.1 hu
  choose p hp hp' using fun j => exists_rat_btwn (NNReal.coe_lt_coe.mpr
    (contactThreshold_strict (hm (j+1)).1 (hm j).1 (hv (Nat.lt_succ_self j))))
  let S : Samples (initial h) :=
    { s := fun j => v j
      mem := fun j => (hm j).1
      anti := hv
      start := NNReal.coe_le_coe.mp (hm 0).2.2.le
      p := fun j => ⟨p j,(NNReal.coe_nonneg _).trans (hp j).le⟩
      lower := fun j => NNReal.coe_le_coe.mp (hp j).le
      upper := fun j => NNReal.coe_lt_coe.mp (hp' j) }
  refine ⟨S,v,fun j => Nat.casesOn j (cut P 1) p,fun _ => rfl,⟨rfl,fun _ => rfl,?_⟩⟩
  rintro (_|j)
  · exact hu
  exact Rat.cast_lt.mp ((hm (j+1)).2.1.trans (hp j))

end ProofAtlas.FPP.Exclusion

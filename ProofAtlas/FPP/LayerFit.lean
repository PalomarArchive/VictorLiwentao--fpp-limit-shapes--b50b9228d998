module

public import ProofAtlas.FPP.LayerContinuity

/-! # Simultaneous interpolation in every separated sample of directions -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

variable {F : Responses} {ε : ℝ} {b : ℕ → ℝ}

theorem Scales.height_mem (T : Scales F ε) (hb : b ∈ enlargedCube ℕ) (j : ℕ) :
    heights T.τ b j ∈ domain (Fin j) := by
  have hp (i : ℕ) : 0 < T.τ i * b i := mul_pos (T.pos i) (by linarith [hb.1 i])
  exact ⟨fun i ↦ hp i,(hp j).le⟩

theorem Scales.term_small (T : Scales F ε) (j : ℕ) : 3*T.τ j < min 1 ε := by
  have h := T.summable.le_tsum j (fun i _ ↦ (T.pos i).le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num)) T.total

namespace Samples

variable {A : Initial} (S : Samples A) (T : Scales S.response ε)

theorem full_split (hb : b ∈ enlargedCube ℕ) (j : ℕ) (t : ℝ) :
    S.full T.τ b t = S.layer j (heights T.τ b j) t +
      ∑' i, T.τ (i+(j+1)) * b (i+(j+1)) * S.flag (i+(j+1)) t := by
  rw [full, ← (S.term_summable T.pos T.summable hb t).sum_add_tsum_nat_add (j+1),
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp only [layer, heights, add_assoc]

theorem sample_split (hb : b ∈ enlargedCube ℕ) (j : ℕ) :
    sample (S.full T.τ b) (S.s j) - sample (S.layer j (heights T.τ b j)) (S.s j) ∈
      Icc 0 (T.size j/128) := by
  have hh := T.height_mem hb j
  have hl := S.layer_bounded hh
  have hu := S.full_bounded T.pos T.summable hb
  have hle : S.layer j (heights T.τ b j) ≤ S.full T.τ b := by
    intro t
    rw [S.full_split T hb j t]
    exact le_add_of_nonneg_right (S.tail_bound T.pos T.summable hb _ _).1
  refine ⟨sub_nonneg.mpr (hl.sample_mono hu hle _),?_⟩
  have hx : sample (S.layer j (heights T.τ b j)) (S.s j) ≤ 2 := by
    have h := (S.regular.positive j _ hh.1 _ (show 0 < T.τ j*b j from
      mul_pos (T.pos j) (by linarith [hb.1 j]))).2
    change sample (S.layer j (heights T.τ b j)) (S.s j) - 1 ≤ T.τ j*b j at h
    linarith [(lt_min_iff.mp (T.term_small j)).1, mul_le_mul_of_nonneg_left (hb.2 j) (T.pos j).le]
  have ht : 0 ≤ 3*∑' i, T.τ (i+(j+1)) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun i ↦ (T.pos _).le)
  have hv := hu.sample_increase hl ht
    (fun t ↦ by
      rw [S.full_split T hb j t]
      exact add_le_add_right (S.tail_bound T.pos T.summable hb _ _).2 _) (S.s j)
  linarith only [hv,mul_le_mul_of_nonneg_left hx ht,T.small j]

def transform (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (sample (S.full T.τ b) (S.s j) - 1) / T.size j

theorem near : NearIdentity (S.transform T) := by
  constructor
  · intro j
    have hv : Convex ℝ (enlargedCube ℕ) := convex_Icc _ _
    refine ⟨hv,?_⟩
    intro x hx y hy u v hu hv' he
    have h := (S.full_bounded T.pos T.summable hx).sample_weighted
      (S.full_bounded T.pos T.summable hy)
      (S.full_bounded T.pos T.summable (hv hx hy hu hv' he)) hu hv'
      (fun t ↦ (S.full_affine T.pos T.summable hx hy he t).le) (S.s j)
    simp only [transform,smul_eq_mul,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (T.size_pos _).le
  · intro b hb j
    have hu := abs_le.mp (T.approx b hb j)
    have he := S.sample_split T hb j
    unfold response at hu
    unfold transform
    have ht := T.size_pos j
    have hlo := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp hu.1)
    have hhi := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hu.2)
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ ht, sub_le_iff_le_add, div_le_iff₀ ht]
    constructor <;> linarith [he.1,he.2]
  · apply continuousOn_pi.mpr
    intro j
    exact (((S.full_sample_continuous T.pos T.summable (S.s j)).mono cube_le).sub
      continuousOn_const).div_const _

theorem continuous_fit :
    ∃ g : targetCube ℕ → cube ℕ, Continuous g ∧
      ∀ z : targetCube ℕ, ∀ j,
        sample (S.full T.τ (g z).val) (S.s j) = 1 + T.size j*z.val j := by
  obtain ⟨g,hg,he⟩ := (S.near T).inverse
  refine ⟨g,hg,fun z j ↦ ?_⟩
  have h := congrFun (he z).1 j
  rw [transform,div_eq_iff (T.size_pos j).ne'] at h
  linarith

theorem fit (hε : 0 < ε) :
    ∃ τ size : ℕ → ℝ, (∀ j, 0 < τ j) ∧ Summable τ ∧
      3 * ∑' j, τ j < min 1 ε ∧ (∀ j, 0 < size j) ∧
      ∀ z ∈ targetCube ℕ, ∃ b ∈ cube ℕ,
        ∀ j, sample (S.full τ b) (S.s j) = 1 + size j * z j := by
  obtain ⟨T⟩ := S.regular.scales hε
  obtain ⟨g,_,hg⟩ := S.continuous_fit T
  exact ⟨T.τ,T.size,T.pos,T.summable,T.total,T.size_pos,fun z hz ↦
    ⟨(g ⟨z,hz⟩).val,(g ⟨z,hz⟩).property,hg ⟨z,hz⟩⟩⟩

end Samples
end ProofAtlas.FPP.Interpolation

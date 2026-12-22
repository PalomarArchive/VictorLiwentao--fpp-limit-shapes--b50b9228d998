module

public import ProofAtlas.FPP.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Simultaneously small perturbations in a countable list

Starting from the uniform one-sided response, choose each scale after
all earlier scales. Making it small relative to the previous response
gives a geometric bound for every remaining tail.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace ProofAtlas.FPP.Interpolation

abbrev Responses := (j : ℕ) → ((Fin j → ℝ) × ℝ) → ℝ

structure Regular (F : Responses) : Prop where
  concave : ∀ j, ConcaveOn ℝ (domain (Fin j)) (F j)
  base : ∀ j a, (∀ i, 0 < a i) → F j (a,0) = 0
  positive : ∀ j a, (∀ i, 0 < a i) → ∀ t, 0 < t → 0 < F j (a,t) ∧ F j (a,t) ≤ t

def heights (τ b : ℕ → ℝ) (j : ℕ) : (Fin j → ℝ) × ℝ :=
  (fun i ↦ τ i * b i, τ j * b j)

/-- The simultaneous inequalities (7.2). -/
structure Scales (F : Responses) (ε : ℝ) where
  τ : ℕ → ℝ
  pos : ∀ j, 0 < τ j
  summable : Summable τ
  total : 3 * ∑' j, τ j < min 1 ε
  size : ℕ → ℝ
  size_pos : ∀ j, 0 < size j
  size_le : ∀ j, size j ≤ τ j
  approx : ∀ b ∈ enlargedCube ℕ, ∀ j, |F j (heights τ b j) / size j - b j| ≤ 1/128
  small : ∀ j, 6 * ∑' i, τ (i+(j+1)) ≤ size j / 128

private abbrev Pos := {x : ℝ // 0 < x}

private theorem geom_tail {τ : ℕ → ℝ} (hp : ∀ i, 0 < τ i) (ht : ∀ i, τ (i+1) ≤ τ i / 2)
    (j : ℕ) : Summable (fun i ↦ τ (i+j)) ∧ ∑' i, τ (i+j) ≤ 2 * τ j := by
  have h (i : ℕ) : τ (i+j) ≤ τ j * (1/2)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (ht _).trans (by linarith)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (τ j)
  have hs' := Summable.of_nonneg_of_le (fun i ↦ (hp _).le) h hs
  refine ⟨hs', (hs'.tsum_le_tsum h hs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

variable {F : Responses} {ε : ℝ}

theorem Regular.scales (hF : Regular F) (hε : 0 < ε) : Nonempty (Scales F ε) := by
  choose D hD hu using fun j ↦ uniform_response (hF.concave j) (hF.base j) (hF.positive j)
  have hex (j : ℕ) (a : Fin j → Pos) : ∃ t : Pos,
      6*t.val < min 1 ε ∧
      (∀ i : Fin j, 2048*t.val < D i * (a i).val) ∧
      ∀ b ∈ enlargedCube ℕ,
        |F j (fun i ↦ (a i).val*b i, t.val*b j) / (D j*t.val) - b j| ≤ 1/128 := by
    obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hu j (fun i ↦ (a i).val / 2) (fun i ↦ half_pos (a i).property) (D j/384) (div_pos (hD j).1 (by norm_num)))
    have ht : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i : Fin j, 2048*x < D i * (a i).val := by
      apply eventually_all.mpr
      intro i
      exact ((continuous_const.mul continuous_id).tendsto (0:ℝ)).eventually
        (gt_mem_nhds (show (2048:ℝ)*0 < D i * (a i).val by
          rw [mul_zero]; exact mul_pos (hD i).1 (a i).property))
    have hr' : 0 < min (min 1 ε / 6) (r / 3) := lt_min (div_pos (lt_min zero_lt_one hε) (by norm_num)) (div_pos hr (by norm_num))
    obtain ⟨x,hx,hl,hx'⟩ := (show ∀ᶠ x in 𝓝[>] (0:ℝ),
        0 < x ∧ x < min (min 1 ε / 6) (r / 3) ∧ ∀ i : Fin j, 2048*x < D i * (a i).val from
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
        (((show ∀ᶠ x in 𝓝 (0:ℝ), x < _ from gt_mem_nhds hr').and ht).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨⟨x,hx⟩,by change 6*x < _; linarith [(lt_min_iff.mp hl).1],hx',fun b hb ↦ ?_⟩
    have hb' : 0 < b j := by linarith [hb.1 j]
    have hD' : 0 < D j := (hD j).1
    have hw : x*b j ∈ Ioo (0:ℝ) r := by
      refine ⟨mul_pos hx hb',?_⟩
      linarith [(lt_min_iff.mp hl).2, mul_le_mul_of_nonneg_left (hb.2 j) hx.le]
    have hlow : (fun i ↦ (a i).val/2) ≤ (fun i ↦ (a i).val*b i) := by
      intro i
      change (a i).val/2 ≤ (a i).val*b i
      linarith [mul_le_mul_of_nonneg_left (hb.1 i) (a i).property.le]
    have u := abs_lt.mp (hsub hw _ hlow)
    change |F j (fun i ↦ (a i).val*b i, x*b j) / (D j*x) - b j| ≤ 1/128
    have he : F j (fun i ↦ (a i).val*b i, x*b j) / (D j*x) - b j =
        (F j (fun i ↦ (a i).val*b i, x*b j) / (x*b j) - D j) * b j / D j := by
      field_simp
    rw [he, abs_div, abs_mul, abs_of_pos hb', abs_of_pos hD', div_le_iff₀ hD']
    have hd := mul_le_mul (abs_lt.mpr u).le (hb.2 j) hb'.le (div_nonneg (hD j).1.le (by norm_num))
    linarith [(hD j).1]
  choose f hf using hex
  let step (j : ℕ) (u : (i : ℕ) → i < j → Pos) := f j fun i ↦ u i i.isLt
  let t (j : ℕ) : Pos := Nat.strongRecOn (motive := fun _ ↦ Pos) j step
  have ht (j : ℕ) : t j = f j (fun i ↦ t i) := Nat.strongRecOn_eq step j
  let τ (j : ℕ) := (t j).val
  have hp (j) : 0 < τ j := (t j).property
  have hstep (j : ℕ) : 2048 * τ (j+1) < D j * τ j := by
    unfold τ
    rw [ht (j+1)]
    exact (hf (j+1) (fun i ↦ t i)).2.1 ⟨j,Nat.lt_succ_self j⟩
  have hsize (j : ℕ) : D j * τ j ≤ τ j := mul_le_of_le_one_left (hp _).le (hD j).2
  have hg := geom_tail hp (fun j ↦ by linarith [hstep j,hsize j,hp j])
  refine ⟨τ,hp,by simpa using (hg 0).1,?_,fun j ↦ D j * τ j,
    fun j ↦ mul_pos (hD j).1 (hp j),hsize,?_,?_⟩
  · have h0 : 6 * τ 0 < min 1 ε := by
      unfold τ
      rw [ht]
      exact (hf ..).1
    have hs : ∑' i, τ i ≤ 2 * τ 0 := by simpa using (hg 0).2
    linarith
  · intro b hb j
    unfold heights τ
    rw [ht j]
    exact (hf j (fun i ↦ t i)).2.2 b hb
  · intro j
    linarith [(hg (j+1)).2,hstep j,hp (j+1)]

end ProofAtlas.FPP.Interpolation

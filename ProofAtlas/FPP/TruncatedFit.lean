module

public import ProofAtlas.FPP.Oscillation

/-!
# Re-fitting any finite prefix after deleting the tail

The inverse is solved anew on the finite cube. Padding the parameters by
ones is used only for bounding the time constant from above.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation.Samples

variable {A : Initial} (S : Samples A) {ε : ℝ} (T : Scales S.response ε)
    {m : ℕ} {b : Fin m → ℝ}

def pad (b : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then b ⟨i,h⟩ else 1

theorem pad_mem (hb : b ∈ enlargedCube (Fin m)) : pad b ∈ enlargedCube ℕ := by
  constructor <;> intro i <;> unfold pad <;> split
  · exact hb.1 _
  · norm_num
  · exact hb.2 _
  · norm_num

def short (b : Fin m → ℝ) := S.layer m (fun i ↦ T.τ i*b i,0)

theorem short_mem (hb : b ∈ enlargedCube (Fin m)) :
    (fun i : Fin m ↦ T.τ i*b i,(0:ℝ)) ∈ domain (Fin m) :=
  ⟨fun i ↦ mul_pos (T.pos i) (by linarith [hb.1 i]),le_rfl⟩

theorem short_bounded (hb : b ∈ enlargedCube (Fin m)) : Bounded (S.short T b) :=
  S.layer_bounded (S.short_mem T hb)

theorem short_range (b : Fin m → ℝ) (t : ℝ) :
    S.short T b t = A.X t + ∑ i ∈ Finset.range m, T.τ i * pad b i * S.flag i t := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [short,layer,pad]

theorem short_lower (hb : b ∈ enlargedCube (Fin m)) (j : Fin m) :
    S.layer j (heights T.τ (pad b) j) ≤ S.short T b := by
  intro t
  rw [S.short_range T,layer,heights]
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.τ i * pad b i * S.flag i t),add_assoc,
    ← Finset.sum_range_succ]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono j.isLt) fun i _ _ ↦ (S.term_bound T.pos (pad_mem hb) i t).1) _

theorem short_upper (hb : b ∈ enlargedCube (Fin m)) :
    S.short T b ≤ S.full T.τ (pad b) := by
  intro t
  rw [S.short_range T,full]
  exact add_le_add_right ((S.term_summable T.pos T.summable (pad_mem hb) t).sum_le_tsum _
    (fun i _ ↦ (S.term_bound T.pos (pad_mem hb) i t).1)) _

theorem short_le (hb : b ∈ enlargedCube (Fin m)) (t : ℝ) :
    S.short T b t ≤ A.X t + 3 * ∑' i,T.τ i :=
  (S.short_upper T hb t).trans (S.full_range T.pos T.summable (pad_mem hb) t).2

def shortTransform (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  (sample (S.short T b) (S.s i)-1)/T.size i

theorem short_near (m : ℕ) : NearIdentity (S.shortTransform T (m := m)) := by
  constructor
  · intro j
    have hv : Convex ℝ (enlargedCube (Fin m)) := convex_Icc _ _
    refine ⟨hv,?_⟩
    intro x hx y hy u v hu hv' he
    have hlin (t : ℝ) :
        u*S.short T x t + v*S.short T y t ≤ S.short T (u • x + v • y) t := by
      have h : u • ((fun i : Fin m ↦ T.τ i*x i),(0:ℝ)) +
          v • ((fun i : Fin m ↦ T.τ i*y i),(0:ℝ)) =
          ((fun i : Fin m ↦ T.τ i*(u • x + v • y) i),(0:ℝ)) := by
        ext i
        · change u * (T.τ i*x i) + v * (T.τ i*y i) = T.τ i * (u * x i + v * y i)
          ring
        · change u*0+v*0 = 0; ring
      rw [short,short,short,S.layer_affine _ _ _ he,h]
    have h := (S.short_bounded T hx).sample_weighted (S.short_bounded T hy)
      (S.short_bounded T (hv hx hy hu hv' he)) hu hv' hlin (S.s j)
    simp only [shortTransform,smul_eq_mul,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (T.size_pos _).le
  · intro b hb j
    have hp := pad_mem hb
    have he : pad b j = b j := by simp [pad]
    have hl := (S.layer_bounded (T.height_mem hp j)).sample_mono
      (S.short_bounded T hb) (S.short_lower T hb j) (S.s j)
    have hu := (S.short_bounded T hb).sample_mono (S.full_bounded T.pos T.summable hp)
      (S.short_upper T hb) (S.s j)
    have hh := (abs_le.mp (T.approx _ hp j)).1
    have hk := (abs_le.mp ((S.near T).close _ hp j)).2
    rw [he,response] at hh
    rw [he,transform] at hk
    rw [shortTransform,abs_le]
    constructor
    · refine le_trans (by norm_num : -(1/64:ℝ) ≤ -(1/128)) (hh.trans ?_)
      exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right hl _) (T.size_pos _).le) _
    · exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right
        (sub_le_sub_right hu _) (T.size_pos _).le) _) hk
  · apply continuousOn_pi.mpr
    intro j
    have hc (t : ℝ) : ContinuousOn (fun b : Fin m → ℝ ↦ S.short T b t) (cube _) := by
      unfold short layer
      fun_prop
    have hu (b : Fin m → ℝ) (hb : b ∈ cube _) (t : ℝ) : S.short T b t ≤ 3 :=
      (S.short_le T (cube_le hb) t).trans (by linarith [(A.bound t).2,(lt_min_iff.mp T.total).1])
    exact ((continuous_sample (fun b hb ↦ S.short_bounded T (cube_le hb)) hc
      (by norm_num : (0:ℝ) < 3) hu (S.s j)).sub continuousOn_const).div_const _

theorem short_fit (y : Data T.lo T.hi) (m : ℕ) :
    ∃ b ∈ cube (Fin m), ∀ i : Fin m, sample (S.short T b) (S.s i) = (y i).val := by
  let z := T.normalized y
  let f : targetCube (Fin m) := ⟨fun i ↦ z.val i,fun i ↦ z.property.1 i,fun i ↦ z.property.2 i⟩
  obtain ⟨b,hb⟩ := (S.short_near T m).solve f
  refine ⟨b.val,b.property,fun i ↦ ?_⟩
  have he := congrFun hb i
  change S.shortTransform T b.val i = (T.normalized y).val i at he
  rw [shortTransform,div_eq_iff (T.size_pos i).ne'] at he
  linarith [T.normalized_eq y i]

end ProofAtlas.FPP.Interpolation.Samples

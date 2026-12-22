module

public import ProofAtlas.FPP.Occurrence
public import ProofAtlas.FPP.Constant

/-! # Level one of the generated tests -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Examples

theorem small_integer (a : ℚ) (hd : a.den ≤ 1) (h : |(a:ℝ)| < 1) : a = 0 := by
  have hd' : a.den = 1 := by have := a.den_pos; omega
  have he := Rat.den_mul_eq_num a
  rw [hd',Nat.cast_one,one_mul] at he
  rw [he] at h ⊢
  have hn : |a.num| < 1 := by exact_mod_cast h
  rw [abs_lt] at hn
  rw [show a.num = 0 by omega,Int.cast_zero]

theorem kept_zero {ν : normalizedLaws} {q : ℚ × ℚ} (h : q ∈ kept ν 1) : q = 0 := by
  obtain ⟨ha,hb,_,j,H,ℓ,hj,hj',hH,hℓ,hHℓ,hsep,_⟩ := h
  have h₁ : H ≤ H * ℓ := Nat.le_mul_of_pos_right _ hℓ
  rw [show H = 1 by omega,show j = 1 by omega,coeffNorm,Nat.cast_one,mul_one,div_one] at hsep
  ext
  · exact small_integer _ ha (by linarith [abs_nonneg (q.2:ℝ)])
  · exact small_integer _ hb (by linarith [abs_nonneg (q.1:ℝ)])

theorem lower_one (ν : normalizedLaws) (x : Direction) : lower ν x 1 = 0 := by
  rcases lower_attained ν x 1 with h | ⟨q,hq,he⟩
  · exact h
  rw [← he,kept_zero hq]
  simp [functional_apply]

theorem upper_one (ν : normalizedLaws) (x : Direction) : upper ν x 1 = 1458 := by
  rcases upper_attained ν x 1 with h | ⟨_,⟨_,h₁,h₂⟩,_⟩
  · exact h
  omega

theorem first_nonempty : (Finset.univ : Finset (Grid 1)).Nonempty :=
  ⟨snap 1 eastDirection,Finset.mem_univ _⟩

def firstMax (K : Set Plane) : ℝ :=
  Finset.univ.sup' first_nonempty (fun i => radial K (direction (by decide : 0 < 1) i))

theorem first_evaluation (K : Set Plane) : test K 0 = firstMax K / 1458 := by
  rw [test_eq_phi,phi,Test.value]
  apply eq_of_forall_ge_iff
  intro b
  rw [Finset.inf'_le_iff,div_le_iff₀ (by norm_num)]
  simp only [Nat.zero_add,Nat.cast_one]
  constructor
  · rintro ⟨π,_,hπ⟩
    obtain ⟨c,_,hcb,hc⟩ := (rowValue_le_iff zero_lt_one _ _ _ _).mp hπ
    apply Finset.sup'_le
    intro i _
    have h := (max_le_iff.mp (max_le_iff.mp (hc i)).2).1
    rw [Rat.cast_one,div_one,table_hi,upper_one] at h
    change radial K (direction (Nat.succ_pos 0) i) - c * 1458 ≤ b - c at h
    linarith
  intro h
  have hnn (i : Grid 1) : 0 ≤ radial K (direction (by decide) i) := by
    exact div_nonneg zero_le_one (Real.sSup_nonneg fun _ ha => ha.1)
  have he (i : Grid 1) : radial K (direction (by decide) i) ≤ b * 1458 :=
    (Finset.le_sup' (fun i => radial K (direction (by decide : 0 < 1) i))
      (Finset.mem_univ i)).trans h
  have hb : 0 ≤ b := by linarith [(hnn (snap 1 eastDirection)).trans (he _)]
  refine ⟨Classical.choice (rows_nonempty 0),Finset.mem_univ _,
    rowValue_le_of_cover zero_lt_one _ _ _ hb (fun i => ?_)⟩
  rw [table_lo,table_hi,lower_one,upper_one,mul_zero]
  exact ⟨hnn i,he i⟩

def unitSquare : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
def unitDiamond : Set Plane := {x | oneNorm x ≤ 1}

theorem radial_square (x : Direction) : radial unitSquare x = 1 := by
  have hm (v : Plane) : v ∈ unitSquare ↔ ‖v‖ ≤ 1 := by
    simp only [unitSquare,mem_prod,mem_Icc,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  have he : IsGreatest {a : ℝ | 0 ≤ a ∧ a • x.val ∈ unitSquare} 1 := by
    constructor
    · simp [hm,x.property]
    · intro a ha
      simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1,x.property] using (hm _).mp ha.2
  rw [radial,ProofAtlas.FPP.radius,he.csSup_eq,div_one]

theorem radial_diamond (x : Direction) : radial unitDiamond x = oneNorm x.val := by
  have h : limitShape unitEdgeLaw = unitDiamond := by
    ext v
    simp [limitShape,unitDiamond,lawTime_unit]
  simpa [h,lawTime_unit] using ((limitShape_iff_radial (limitShape_compact unitEdgeLaw)
    (limitShape_convex unitEdgeLaw) (zero_interior_limitShape unitEdgeLaw) unitEdgeLaw).mp rfl x)

theorem first_square : test unitSquare 0 = 1/1458 := by
  rw [first_evaluation,firstMax]
  simp [radial_square]

theorem first_diamond : test unitDiamond 0 = 1/729 := by
  have h : firstMax unitDiamond = 2 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rw [radial_diamond]
      generalize direction _ i = x
      have hx := x.property
      rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs] at hx
      unfold oneNorm
      linarith [le_max_left |x.val.1| |x.val.2|,le_max_right |x.val.1| |x.val.2|]
    · let i : Grid 1 := ⟨(⟨1,by decide⟩,⟨1,by decide⟩),by decide⟩
      refine le_trans ?_ (Finset.le_sup' (fun j =>
        radial unitDiamond (direction (by decide : 0 < 1) j)) (Finset.mem_univ i))
      rw [radial_diamond]
      norm_num [oneNorm,direction,i]
  rw [first_evaluation,h]
  norm_num

theorem enlarged_size {H ℓ n : ℕ} (hH : 0 < H) (hHℓ : H * ℓ ≤ n) (i : Vertex) :
    (enlarged H ℓ i).ncard ≤ (3*n)^2 := by
  let I (x : ℤ) := Ico (x * ℓ - (H:ℤ)*ℓ) ((x+1)*ℓ + (H:ℤ)*ℓ)
  have hm (x : ℤ) : (I x).ncard ≤ 3*n := by
    have h₁ : ℓ ≤ H*ℓ := Nat.le_mul_of_pos_left _ hH
    have h₂ : (H:ℤ)*ℓ ≤ n := by exact_mod_cast hHℓ
    unfold I
    rw [← Finset.coe_Ico,ncard_coe_finset,Int.card_Ico,add_mul,one_mul]
    omega
  change (I i.1 ×ˢ I i.2).ncard ≤ _
  rw [ncard_prod,sq]
  exact Nat.mul_le_mul (hm _) (hm _)

theorem mesh_size {n : ℕ} (hn : 0 < n) :
    (Rounding.mesh n).ncard = n^5+1 := by
  let f := fun i : ℕ => (i:ℝ≥0)/n
  have hf : Function.Injective f := by
    intro i j h
    exact_mod_cast (div_left_inj' (show (n:ℝ≥0) ≠ 0 by positivity)).mp h
  rw [show Rounding.mesh n = f '' (↑(Finset.Icc 0 (n^5)) : Set ℕ) by
    ext x; simp [Rounding.mesh,f,eq_comm],
    ncard_image_of_injective _ hf,ncard_coe_finset,Nat.card_Icc,Nat.sub_zero]

end Examples

end ProofAtlas.FPP.Lattice

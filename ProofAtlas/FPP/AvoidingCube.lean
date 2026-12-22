module

public import ProofAtlas.FPP.PrefixMatch
public import ProofAtlas.FPP.CompactAtoms

/-!
# A Hilbert cube of data avoiding every finite law

After a fixed prefix, reserve disjoint consecutive blocks of lengths
2, 4, 6, ... . In block k choose a closed nondegenerate subbox missing
the compact data of laws with at most k atoms bounded by k. Moving
along a diagonal in each block already gives a Hilbert cube.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

private abbrev Blocks := (k : ℕ) × Fin (2*(k+1))

private def slot (m : ℕ) (u : Blocks) : ℕ := m + u.1*(u.1+1) + u.2

private theorem slot_order (m : ℕ) (x y : Blocks) (h : x.1 < y.1) : slot m x < slot m y := by
  have h₀ : (x.1+1)*(x.1+2) ≤ y.1*(y.1+1) :=
    Nat.mul_le_mul h (Nat.succ_le_succ h)
  unfold slot
  nlinarith [x.2.isLt]

private theorem slot_injective (m : ℕ) : Function.Injective (slot m) := by
  intro x y h
  have he : x.1 = y.1 := le_antisymm
    (le_of_not_gt fun hl ↦ (slot_order m y x hl).ne h.symm)
    (le_of_not_gt fun hl ↦ (slot_order m x y hl).ne h)
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at he
  subst j
  unfold slot at h
  exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel h))

variable {lo hi : ℕ → ℝ}

private theorem narrow_block (h : ∀ i, lo i < hi i) (m k : ℕ) (X : ℕ → Plane) :
    ∃ a b : Fin (2*(k+1)) → ℝ, (∀ i, a i < b i) ∧
      (Set.pi univ (fun i ↦ Icc (a i) (b i))) ⊆
        (Set.pi univ (fun i ↦ Ioo (lo (slot m ⟨k,i⟩)) (hi (slot m ⟨k,i⟩)))) ∩
          (boundedData (k+1) ((k+1:ℕ):ℝ≥0) (fun i ↦ X (slot m ⟨k,i⟩)))ᶜ := by
  apply boundedData_avoid_box (by omega) (by positivity) _
    (isOpen_set_pi (finite_univ) fun _ _ ↦ isOpen_Ioo)
  exact Set.pi_nonempty_iff.mpr fun i ↦
    let ⟨x,hx⟩ := exists_between (h (slot m ⟨k,i⟩))
    ⟨x,fun _ ↦ hx⟩

def NoFiniteLaw (K : Set Plane) : Prop :=
  ∀ ν : AdmissibleLaw, ∀ k : ℕ, FewAtoms ν.val k → limitShape ν ≠ K

theorem avoiding_cube (h : ∀ i, lo i < hi i) (m : ℕ) (z : Data lo hi) (X : ℕ → Plane) :
    ∃ f : (ℕ → unitInterval) → Data lo hi, IsClosedEmbedding f ∧
      (∀ y i, i < m → f y i = z i) ∧
      ∀ y (K : Set Plane), (∀ i, gauge K (X i) = (f y i).val) → NoFiniteLaw K := by
  choose a b hab hs using fun k ↦ narrow_block h m k X
  let e (u : Blocks) := (iccHomeoI (a u.1 u.2) (b u.1 u.2) (hab u.1 u.2)).symm
  let g (u : Blocks) (y : ℕ → unitInterval) : ℝ := (e u (y u.1)).val
  let p := Function.extend (slot m) g (fun i (_ : ℕ → unitInterval) ↦ (z i).val)
  have he (u : Blocks) : p (slot m u) = g u := (slot_injective m).extend_apply ..
  have hout (i : ℕ) (hi : i ∉ range (slot m)) : p i = (fun _ ↦ (z i).val) :=
    Function.extend_apply' _ _ _ hi
  have hp (k : ℕ) (y : ℕ → unitInterval) :
      (fun i : Fin (2*(k+1)) ↦ p (slot m ⟨k,i⟩) y) ∈
        (Set.pi univ (fun i ↦ Ioo (lo (slot m ⟨k,i⟩)) (hi (slot m ⟨k,i⟩)))) ∩
          (boundedData (k+1) ((k+1:ℕ):ℝ≥0) (fun i ↦ X (slot m ⟨k,i⟩)))ᶜ := by
    apply hs
    intro i _
    dsimp only
    rw [he]
    exact (e ⟨k,i⟩ (y k)).property
  have hmem (y : ℕ → unitInterval) (i : ℕ) : p i y ∈ Icc (lo i) (hi i) := by
    by_cases hi : i ∈ range (slot m)
    · obtain ⟨⟨k,i⟩,rfl⟩ := hi
      exact Ioo_subset_Icc_self ((hp k y).1 i (mem_univ _))
    rw [hout _ hi]
    exact (z i).property
  let f (y : ℕ → unitInterval) : Data lo hi := fun i ↦ ⟨p i y,hmem y i⟩
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    have hc : Continuous (p i) := by
      by_cases hi : i ∈ range (slot m)
      · obtain ⟨u,rfl⟩ := hi
        rw [he]
        exact continuous_subtype_val.comp ((e u).continuous.comp (continuous_apply _))
      rw [hout _ hi]
      exact continuous_const
    exact hc.subtype_mk (fun y ↦ hmem y i)
  have hinj : Function.Injective f := by
    intro x y hxy
    funext k
    let u : Blocks := ⟨k,⟨0,by omega⟩⟩
    have hv : p (slot m u) x = p (slot m u) y := congrArg Subtype.val (congrFun hxy _)
    rw [he] at hv
    exact (e u).injective (Subtype.ext hv)
  refine ⟨f,hf.isClosedEmbedding hinj,?_,?_⟩
  · intro y i hi
    have hi' : i ∉ range (slot m) := by
      rintro ⟨u,rfl⟩
      unfold slot at hi
      omega
    exact Subtype.ext (congrFun (hout _ hi') y)
  · intro y K hK
    apply no_finite_competitor
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨2*(k+1),fun i ↦ X (slot m ⟨k,i⟩),?_⟩
    simp_rw [hK]
    exact (hp k y).2

end ProofAtlas.FPP.Interpolation

module

public import ProofAtlas.FPP.RationalLayers
public import ProofAtlas.FPP.BoxCertificate

/-!
# Approximating the box of a jump plan by integer grids

Round every lower endpoint up and every upper endpoint down. The vertices
stay in the original box and converge to the vertices defining the strict
face estimates. Eventually the entire middle third of every output
interval is admissible simultaneously.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Layers.Mesh
open Set Filter Topology
open scoped NNReal

variable {j : ℕ} {S : Slot j → ℝ} {ε : ℝ≥0}

private theorem ceil_lower (x : ℝ) {n : ℕ} (hn : 0 < n) :
    x ≤ (⌈x*n⌉ : ℤ) / (n:ℝ) :=
  (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Int.le_ceil _)

private theorem floor_upper (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (⌊x*n⌋ : ℤ) / (n:ℝ) ≤ x :=
  (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Int.floor_le _)

private theorem ceil_tends (x : ℝ) :
    Tendsto (fun n : ℕ => (⌈x*n⌉ : ℤ) / (n:ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => x + 1 / (n:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hn => ceil_lower x hn) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Int.ceil_lt_add_one _).le

private theorem floor_tends (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊x*n⌋ : ℤ) / (n:ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => x - 1 / (n:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    ((eventually_gt_atTop 0).mono fun _ hn => floor_upper x hn)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [Int.lt_floor_add_one (x*n)]

private theorem update_input (n : ℕ) (x y : Code j) (i : Slot j) :
    input n (Function.update x i (y i)) = Function.update (input n x) i (input n y i) := by
  funext r
  by_cases hr : r = i
  · subst r
    simp [input]
  simp [input,hr]

private theorem update_mem {a b x y : Input j} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (i : Slot j) : Function.update x i (y i) ∈ Icc a b := by
  constructor <;> intro r <;> by_cases hr : r = i
  · subst r
    simpa using hy.1 i
  · rw [Function.update_of_ne hr]
    exact hx.1 r
  · subst r
    simpa using hy.2 i
  · rw [Function.update_of_ne hr]
    exact hx.2 r

private theorem vertex_tends (D : Plan S ε) {x y : ℕ → Code j} {X Y : Input j}
    (hX : X ∈ Icc D.lo D.hi) (hY : Y ∈ Icc D.lo D.hi)
    (hx : Tendsto (fun n => input n (x n)) atTop (𝓝 X))
    (hy : Tendsto (fun n => input n (y n)) atTop (𝓝 Y))
    (h₁ : ∀ᶠ n in atTop, input n (x n) ∈ Icc D.lo D.hi)
    (h₂ : ∀ᶠ n in atTop, input n (y n) ∈ Icc D.lo D.hi) (i : Slot j) :
    Tendsto (fun n => samples S (input n (Function.update (x n) i (y n i))) i)
      atTop (𝓝 (samples S (Function.update X i (Y i)) i)) := by
  simp only [update_input]
  have hu := hx.update i (tendsto_pi_nhds.mp hy i)
  have hw := D.continuous_samples.continuousWithinAt (update_mem hX hY i)
  exact tendsto_pi_nhds.mp (hw.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu,(h₁.and h₂).mono fun _ h => update_mem h.1 h.2 i⟩)) i

private theorem code_mem (D : Plan S ε) {n : ℕ} (hn : 0 < n)
    {x : Code j} (hx : input n x ∈ Icc D.lo D.hi) (i : Slot j) :
    x i ∈ Icc (-(n:ℤ)) n := by
  have h₁ : -1 ≤ D.lo i := by
    rcases i with _ | (i | i)
    · norm_num [Plan.lo]
    · simp only [Plan.lo]
      exact (neg_nonpos.mpr zero_le_one).trans (NNReal.coe_nonneg _)
    · simp only [Plan.lo,neg_le_neg_iff]
      exact_mod_cast (D.q_odd i).le.trans (contactThreshold_le_one (D.ordered.mem _))
  have h₂ : D.hi i ≤ 1 := by
    rcases i with _ | (i | i)
    · simp only [Plan.hi]
      exact_mod_cast (show D.H ≤ 1 from le_self_add.trans D.small.le)
    · simp only [Plan.hi]
      exact_mod_cast D.u_le_one i
    · simp only [Plan.hi]
      exact (neg_nonpos.mpr (NNReal.coe_nonneg _)).trans zero_le_one
  have hl := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (h₁.trans (hx.1 i))
  have hu := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ((hx.2 i).trans h₂)
  rw [neg_one_mul] at hl
  rw [one_mul] at hu
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem plan_sequence (D : Plan S ε) :
    ∃ a b : ℕ → Code j, ∀ᶠ n : ℕ in atTop,
      (∀ i, a n i ∈ Icc (-(n:ℤ)) n ∧ b n i ∈ Icc (-(n:ℤ)) n ∧ a n i < b n i) ∧
      cost (b n) ≤ n ∧ (cost (b n):ℝ) / n < ε ∧
      ∀ i, samples S (input n (Function.update (b n) i (a n i))) i ≤ (2*D.left i + D.right i)/3 ∧
        (D.left i + 2*D.right i)/3 ≤ samples S (input n (Function.update (a n) i (b n i))) i := by
  let a : ℕ → Code j := fun n i => ⌈D.lo i*n⌉
  let b : ℕ → Code j := fun n i => ⌊D.hi i*n⌋
  have ha : Tendsto (fun n => input n (a n)) atTop (𝓝 D.lo) :=
    tendsto_pi_nhds.mpr fun i => ceil_tends _
  have hb : Tendsto (fun n => input n (b n)) atTop (𝓝 D.hi) :=
    tendsto_pi_nhds.mpr fun i => floor_tends _
  have hg : ∀ᶠ n in atTop, ∀ i, input n (a n) i < input n (b n) i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp ha i).eventually_lt
      (tendsto_pi_nhds.mp hb i) (D.input_gap i)
  have hm : ∀ᶠ n in atTop, input n (a n) ∈ Icc D.lo D.hi ∧ input n (b n) ∈ Icc D.lo D.hi := by
    filter_upwards [hg,eventually_gt_atTop 0] with n h hn
    have h₁ : D.lo ≤ input n (a n) := fun i => ceil_lower _ hn
    have h₂ : input n (b n) ≤ D.hi := fun i => floor_upper _ hn
    have h₃ : input n (a n) ≤ input n (b n) := fun i => (h i).le
    exact ⟨⟨h₁,h₃.trans h₂⟩,⟨h₁.trans h₃,h₂⟩⟩
  have hL : D.lo ∈ Icc D.lo D.hi := ⟨le_rfl,fun i => (D.input_gap i).le⟩
  have hU : D.hi ∈ Icc D.lo D.hi := ⟨hL.2,le_rfl⟩
  have ht : ∀ᶠ n in atTop, ∀ i,
      samples S (input n (Function.update (b n) i (a n i))) i ≤ (2*D.left i + D.right i)/3 ∧
      (D.left i + 2*D.right i)/3 ≤ samples S (input n (Function.update (a n) i (b n i))) i := by
    rw [eventually_all]
    intro i
    have hl := D.lower_face _ (update_mem hU hL i) i (by simp)
    have hu := D.upper_face _ (update_mem hL hU i) i (by simp)
    have h₁ := vertex_tends D hU hL hb ha (hm.mono fun _ h => h.2) (hm.mono fun _ h => h.1) i
    have h₂ := vertex_tends D hL hU ha hb (hm.mono fun _ h => h.1) (hm.mono fun _ h => h.2) i
    exact (h₁.eventually (ge_mem_nhds (by linarith [D.output_gap i]))).and
      (h₂.eventually (le_mem_nhds (by linarith [D.output_gap i])))
  refine ⟨a,b,?_⟩
  filter_upwards [eventually_gt_atTop 0,hg,hm,ht] with n hn h m t
  refine ⟨fun i => ⟨code_mem D hn m.1 i,code_mem D hn m.2 i,?_⟩,?_,?_,t⟩
  · have h' := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (h i)
    exact_mod_cast h'
  · have h' := NNReal.coe_le_coe.mpr (D.cap_le_two m.2)
    rw [cap_eq,NNReal.coe_ofNat] at h'
    have hd : (cost (b n):ℝ) / n ≤ 1 := by linarith
    rw [div_le_iff₀ (by positivity),one_mul] at hd
    exact_mod_cast hd
  · have h' := NNReal.coe_lt_coe.mpr ((D.cap_le m.2).trans_lt D.cap_room)
    rw [cap_eq,NNReal.coe_add,NNReal.coe_one] at h'
    linarith

end ProofAtlas.FPP.Lattice.Layers.Mesh

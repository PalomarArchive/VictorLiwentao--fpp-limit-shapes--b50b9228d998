module

public import ProofAtlas.FPP.EdgeFunction
public import ProofAtlas.FPP.Cone

/-! # Separated cuts and the finite prefixes of the countable layer model -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

structure Initial where
  X : ℝ → ℝ
  meas : Measurable X
  bound : ∀ t, X t ∈ Icc 1 2
  p : ℝ≥0
  le : p ≤ 1
  atom : ∀ t ≤ (1:ℝ), X t = 1 ↔ t ≤ (p : ℝ)

def unit : Initial where
  X _ := 1
  meas := measurable_const
  bound _ := ⟨le_rfl,by norm_num⟩
  p := 1
  le := le_rfl
  atom t ht := by simp [ht]

structure Samples (A : Initial) where
  s : ℕ → ℝ
  mem : ∀ j, s j ∈ Icc (0:ℝ) 1
  anti : StrictAnti s
  start : contactThreshold (s 0) ≤ A.p
  p : ℕ → ℝ≥0
  lower : ∀ j, contactThreshold (s (j+1)) ≤ p j
  upper : ∀ j, p j < contactThreshold (s j)

variable {A : Initial}

def samplesOf (s : ℕ → ℝ) (hs : ∀ j, s j ∈ Icc (0:ℝ) 1) (ha : StrictAnti s)
    (h : contactThreshold (s 0) ≤ A.p) : Samples A where
  s := s
  mem := hs
  anti := ha
  start := h
  p j := contactThreshold (s (j+1))
  lower _ := le_rfl
  upper j := contactThreshold_strict (hs _) (hs _) (ha (Nat.lt_succ_self j))

namespace Samples
variable (S : Samples A)

theorem le_initial (j : ℕ) : contactThreshold (S.s j) ≤ A.p :=
  (contactThreshold_mono (S.mem _) (S.mem _) (S.anti.antitone (Nat.zero_le _))).trans S.start

theorem cut_lt (j : ℕ) : S.p j < A.p := (S.upper j).trans_le (S.le_initial j)

theorem cut_anti : StrictAnti S.p := by
  intro i j hij
  exact (S.upper j).trans_le ((contactThreshold_mono (S.mem _) (S.mem _)
    (S.anti.antitone (Nat.succ_le_of_lt hij))).trans (S.lower i))

def flag (j : ℕ) (t : ℝ) : ℝ := (Ioc (S.p j : ℝ) (A.p : ℝ)).indicator (fun _ ↦ 1) t

theorem flag_meas (j : ℕ) : Measurable (S.flag j) :=
  measurable_const.indicator measurableSet_Ioc

theorem flag_bound (j : ℕ) (t : ℝ) : S.flag j t ∈ Icc (0:ℝ) 1 := by
  unfold flag
  by_cases h : t ∈ Ioc (S.p j : ℝ) (A.p : ℝ) <;> simp [h]

theorem flag_zero (j : ℕ) {t : ℝ} (ht : t ≤ (S.p j : ℝ)) : S.flag j t = 0 := by
  unfold flag
  exact indicator_of_notMem (fun h ↦ ht.not_gt h.1) _

theorem flag_one (j : ℕ) {t : ℝ} (ht : (S.p j : ℝ) < t) (hu : t ≤ (A.p : ℝ)) :
    S.flag j t = 1 :=
  indicator_of_mem (show t ∈ Ioc (S.p j : ℝ) (A.p : ℝ) from ⟨ht,hu⟩) (fun _ ↦ 1)

def full (τ b : ℕ → ℝ) (t : ℝ) : ℝ := A.X t + ∑' j, τ j * b j * S.flag j t

def layer (j : ℕ) (x : (Fin j → ℝ) × ℝ) (t : ℝ) : ℝ :=
  A.X t + (∑ i : Fin j, x.1 i * S.flag i t) + x.2 * S.flag j t

def response : Responses := fun j x ↦ sample (S.layer j x) (S.s j) - 1

variable {j : ℕ} {x : (Fin j → ℝ) × ℝ} {a : Fin j → ℝ}

theorem layer_bounded (hx : x ∈ domain (Fin j)) : Bounded (S.layer j x) := by
  refine ⟨?_,?_,2 + (∑ i : Fin j, x.1 i) + x.2,?_⟩
  · have hsum : Measurable (fun t ↦ ∑ i : Fin j, x.1 i * S.flag i t) :=
      Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (S.flag_meas i)
    exact (A.meas.add hsum).add (measurable_const.mul (S.flag_meas j))
  · intro t
    exact (A.bound t).1.trans ((le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i).le (S.flag_bound i t).1)).trans
        (le_add_of_nonneg_right (mul_nonneg hx.2 (S.flag_bound j t).1)))
  · intro t
    exact add_le_add (add_le_add (A.bound t).2 (Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hx.1 i).le (S.flag_bound i t).2))
        (mul_le_of_le_one_right hx.2 (S.flag_bound j t).2)

private theorem layer_eq_one (hx : x ∈ domain (Fin j)) {t : ℝ} (ht : t ≤ 1) :
    S.layer j x t = 1 ↔ t ≤ (A.p : ℝ) ∧
      (∀ i : Fin j, t ≤ (S.p i : ℝ)) ∧ (0 < x.2 → t ≤ (S.p j : ℝ)) := by
  have hp (i : Fin j) : 0 ≤ x.1 i * S.flag i t :=
    mul_nonneg (hx.1 i).le (S.flag_bound i t).1
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hp i)
  have hh := mul_nonneg hx.2 (S.flag_bound j t).1
  unfold layer
  constructor
  · intro he
    have hu := (A.atom t ht).mp (by linarith [(A.bound t).1] : A.X t = 1)
    refine ⟨hu,fun i ↦ ?_,fun ht' ↦ ?_⟩
    · by_contra! h
      have hv := Finset.single_le_sum (s := Finset.univ) (fun i _ ↦ hp i) (Finset.mem_univ i)
      rw [S.flag_one i h hu, mul_one] at hv
      linarith [(A.bound t).1,hx.1 i]
    · by_contra! h
      rw [S.flag_one j h hu, mul_one] at he
      linarith [(A.bound t).1]
  · rintro ⟨hu,hi,hj⟩
    have he : x.2 * S.flag j t = 0 := by
      rcases hx.2.eq_or_lt with h | h
      · rw [← h,zero_mul]
      · rw [S.flag_zero j (hj h),mul_zero]
    simp only [he, (A.atom t ht).mpr hu, add_zero]
    rw [Finset.sum_eq_zero (fun i _ ↦ by rw [S.flag_zero i (hi i),mul_zero]),add_zero]

theorem layer_contact (ha : ∀ i, 0 < a i) : sample (S.layer j (a,0)) (S.s j) = 1 := by
  have hx : (a,0) ∈ domain (Fin j) := ⟨ha,le_rfl⟩
  cases j with
  | zero =>
    apply ((S.layer_bounded hx).contact (S.mem _) A.le ?_).mpr S.start
    intro t ht
    simp [S.layer_eq_one hx ht]
  | succ j =>
    apply ((S.layer_bounded hx).contact (S.mem _) ((S.cut_lt j).le.trans A.le) ?_).mpr
      (S.lower j)
    intro t ht
    rw [S.layer_eq_one hx ht]
    refine ⟨fun h ↦ h.2.1 (Fin.last j),fun h ↦
      ⟨h.trans (NNReal.coe_le_coe.mpr (S.cut_lt j).le), fun i ↦ ?_, by simp⟩⟩
    exact h.trans (NNReal.coe_le_coe.mpr (S.cut_anti.antitone (Nat.le_of_lt_succ i.isLt)))

theorem layer_noncontact (hx : x ∈ domain (Fin j)) (h : 0 < x.2) :
    1 < sample (S.layer j x) (S.s j) := by
  have hu := S.layer_bounded hx
  refine lt_of_le_of_ne (hu.sample_ge_one (S.mem _)) (fun he ↦ (S.upper j).not_ge ?_)
  apply (hu.contact (S.mem j) ((S.cut_lt j).le.trans A.le) ?_).mp he.symm
  intro t ht
  rw [S.layer_eq_one hx ht]
  refine ⟨fun hr ↦ hr.2.2 h, fun hr ↦
    ⟨hr.trans (NNReal.coe_le_coe.mpr (S.cut_lt j).le), fun i ↦ ?_,fun _ ↦ hr⟩⟩
  exact hr.trans (NNReal.coe_le_coe.mpr (S.cut_anti i.isLt).le)

end Samples
end ProofAtlas.FPP.Interpolation

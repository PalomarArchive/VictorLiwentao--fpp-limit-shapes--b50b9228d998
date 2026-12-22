module

public import ProofAtlas.FPP.StageSupply

/-!
# The rational stages and their countably supported limit

The search puts a bound on both the mass moved and the excess height
of each new level. A point leaves the atom at one at most once. Thus
the pointwise limit is eventually equal to one of the rational stages,
and the height bound gives a uniform gauge estimate independently of
the mass estimate.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

def stage : ℕ → State
  | 0 => ⟨[],1,by simp, reserve_lt_one,zero_lt_one⟩
  | n+1 => next supply (stage n) (n+1) (Nat.succ_pos n)

theorem step (n : ℕ) :
    ∃ Q : Code, Extends (stage n).code Q (stage n).budget ∧
    (stage (n+1)).code = (stage n).code ++ Q ∧
    (stage (n+1)).budget ≤ (stage n).budget / 2 ∧
    ∃ Y, Gap (n+1) (stage (n+1)).code (16 * (stage (n+1)).budget) Y := by
  rw [stage]
  exact next_spec supply (stage n) _ _

theorem budget_half (n : ℕ) : (stage (n+1)).budget ≤ (stage n).budget / 2 := by
  obtain ⟨_,_,_,hb,_⟩ := step n
  exact hb

theorem budget_geometric (n : ℕ) : (stage n).budget ≤ (1/2:ℚ)^n := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    exact (budget_half n).trans (by rw [pow_succ]; linarith)

theorem budget_tendsto : Tendsto (fun n => ((stage n).budget:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun n => Rat.cast_nonneg.mpr (stage n).pos.le) (fun n => ?_)
  simpa using (Rat.cast_le (K := ℝ)).mpr (budget_geometric n)

theorem budget_small {ε : ℚ} (hε : 0 < ε) : ∃ n, 2 * (stage n).budget < ε := by
  have h := budget_tendsto.const_mul 2
  rw [mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds (Rat.cast_pos.mpr hε))).exists
  exact ⟨n,by exact_mod_cast hn⟩

/-- An effective precision choice for both the mass and the shape. -/
def depth (ε : ℚ) (hε : 0 < ε) := Nat.find (budget_small hε)

theorem depth_spec (ε : ℚ) (hε : 0 < ε) :
    2 * (((stage (depth ε hε)).budget):ℝ) < (ε:ℝ) := by
  simpa [depth] using (Rat.cast_lt (K := ℝ)).mpr (Nat.find_spec (budget_small hε))

noncomputable section
variable {P Q : Code} {u : ℚ} {n m : ℕ} {t : ℝ}

theorem append_outside (Q : Code) (ht : X P t ≠ 1) : X (P ++ Q) t = X P t := by
  induction P with
  | nil => exact (ht rfl).elim
  | cons a P ih =>
    obtain ⟨r,x⟩ := a
    simp only [List.cons_append,X] at ht ⊢
    split <;> simp_all

theorem append_inside (h : valid P u) (Q : Code) (ht : X P t = 1) :
    X (P ++ Q) t = X Q t := by
  induction P generalizing u with
  | nil => rfl
  | cons a P ih =>
    obtain ⟨r,x⟩ := a
    obtain ⟨⟨_,_,hx,_⟩,hp⟩ := valid_cons.mp h
    simp only [List.cons_append,X] at ht ⊢
    split
    · rename_i hr
      rw [ite_eq_left hr] at ht
      exact (ne_of_gt (show (1:ℝ) < x by exact_mod_cast hx) ht).elim
    · rename_i hr
      rw [ite_eq_right hr] at ht
      exact ih hp ht

def f (n : ℕ) := X (stage n).code
def b (n : ℕ) : ℝ := (stage n).budget
def p (n : ℕ) : ℝ := cut (stage n).code 1

theorem b_pos (n : ℕ) : 0 < b n := Rat.cast_pos.mpr (stage n).pos
theorem b_half (n : ℕ) : b (n+1) ≤ b n / 2 := by
  simpa [b] using (Rat.cast_le (K := ℝ)).mpr (budget_half n)

theorem f_bound (n : ℕ) (t : ℝ) : f n t ∈ Icc (1:ℝ) 2 := X_bound (stage n).ok t

theorem f_stable (ht : f n t ≠ 1) (hm : n ≤ m) : f m t = f n t := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    obtain ⟨Q,_,he,_⟩ := step m
    have hm : f m t ≠ 1 := ih ▸ ht
    exact (show f (m+1) t = f m t by rw [f,he]; exact append_outside Q hm).trans ih

theorem f_stabilizes (t : ℝ) : ∃ n : ℕ, ∀ m ≥ n, f m t = f n t := by
  by_cases h : ∃ n : ℕ, f n t ≠ 1
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,fun _ hm => f_stable hn hm⟩
  push Not at h
  exact ⟨0,fun m _ => (h m).trans (h 0).symm⟩

def F (t : ℝ) := f (f_stabilizes t).choose t

theorem f_tendsto (t : ℝ) : Tendsto (fun n => f n t) atTop (𝓝 (F t)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop (f_stabilizes t).choose).mono
    fun _ hm => ((f_stabilizes t).choose_spec _ hm).symm)

theorem F_range (t : ℝ) : F t ∈ Icc (1:ℝ) 2 := f_bound _ _

theorem F_bounded : Bounded F :=
  ⟨measurable_of_tendsto_metrizable (fun n => X_measurable (stage n).code)
    (tendsto_pi_nhds.mpr f_tendsto),fun t => (F_range t).1,2,fun t => (F_range t).2⟩

theorem F_stable (h : f n t ≠ 1) : F t = f n t := by
  apply tendsto_nhds_unique (f_tendsto t)
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun _ hm => (f_stable h hm).symm)

theorem f_step (n : ℕ) (t : ℝ) : |f (n+1) t - f n t| ≤ b n := by
  by_cases ht : f n t = 1
  · obtain ⟨Q,hq,he,_⟩ := step n
    rw [ht,abs_of_nonneg (sub_nonneg.mpr (f_bound _ _).1)]
    have hh : f (n+1) t = X Q t := by rw [f,he]; exact append_inside (stage n).ok Q ht
    rw [hh]
    linarith [show X Q t ≤ 1 + b n from X_small hq.2.2.2 (stage n).pos.le t]
  rw [f_stable ht (Nat.le_succ n),sub_self,abs_zero]
  exact (b_pos _).le

theorem p_step (n : ℕ) : p n - p (n+1) ≤ b n := by
  obtain ⟨_,hq,he,_⟩ := step n
  rw [p,p,he,cut_append,b]
  exact_mod_cast hq.2.2.1.le

theorem future_bound (hm : n ≤ m) (t : ℝ) :
    |f m t - f n t| ≤ 2*(b n - b m) ∧ p n - p m ≤ 2*(b n - b m) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    constructor
    · linarith only [abs_sub_le (f (m+1) t) (f m t) (f n t),f_step m t,ih.1,b_half m]
    linarith only [p_step m,ih.2,b_half m]

theorem uniform (n : ℕ) (t : ℝ) : |F t - f n t| ≤ 2*b n := by
  have h := ((f_tendsto t).sub_const (f n t)).abs
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop n] with m hm
  linarith [(future_bound hm t).1,b_pos m]

theorem mismatch (n : ℕ) :
    Rounding.uniform {t | F t ≠ f n t} ≤ ENNReal.ofReal (2*b n) := by
  have hm : MeasurableSet {t | F t ≠ f n t} :=
    (measurableSet_eq_fun F_bounded.meas (X_measurable (stage n).code)).compl
  rw [Rounding.uniform,Measure.restrict_apply hm]
  refine le_trans (measure_mono (t := Ioc (p n - 2*b n) (p n)) ?_) ?_
  · rintro t ⟨ht,ht'⟩
    have he : f n t = 1 := Classical.byContradiction (fun h => ht (F_stable h))
    have hr : t ≤ (1:ℚ) := by simpa using ht'.2
    refine ⟨?_,(X_one (stage n).ok hr).mp he⟩
    let m := max n (f_stabilizes t).choose
    have hm : f m t = F t := (f_stabilizes t).choose_spec m (le_max_right ..)
    have hp : p m < t := lt_of_not_ge fun h =>
      ht ((hm.symm.trans ((X_one (stage m).ok hr).mpr h)).trans he.symm)
    have hnm : n ≤ m := le_max_left ..
    linarith [b_pos m,(future_bound hnm t).2]
  rw [Real.volume_Ioc,sub_sub_cancel]

end
end ProofAtlas.FPP.Exclusion

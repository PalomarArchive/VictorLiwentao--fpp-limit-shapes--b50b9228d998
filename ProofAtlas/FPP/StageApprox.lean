module

public import ProofAtlas.FPP.Stages
public import ProofAtlas.FPP.LayerFit

/-! # Rational approximation of perturbations of the atom at one -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

variable {P : Code} {e l : ℚ} {ε : ℝ}

def initial (h : valid P 1) : Initial where
  X := X P
  meas := X_measurable _
  bound := X_bound h
  p := ⟨cut P 1,Rat.cast_nonneg.mpr (cut_pos h).le⟩
  le := by
    change (cut P 1:ℝ) ≤ 1
    exact_mod_cast (bounds h).2.1
  atom t ht := X_one h (by simpa using ht)

def Extends (P Q : Code) (e : ℚ) : Prop :=
  valid Q (cut P 1) ∧ reserve < cut Q (cut P 1) ∧
    cut P 1 - cut Q (cut P 1) < e ∧ small Q e

private theorem step_approx (hε : 0 < ε) {a : ℝ}
    (ha : 1 ≤ a) (ha' : a < 1 + min 1 (e:ℝ)) :
    ∃ x : ℚ, 1 < x ∧ x ≤ 2 ∧ x ≤ 1 + e ∧ |(x:ℝ) - a| < ε := by
  obtain ⟨x,h₁,h₂⟩ := exists_rat_btwn (show a < min (a+ε) (1+min 1 (e:ℝ)) from
    lt_min (by linarith) ha')
  obtain ⟨hh,hu⟩ := lt_min_iff.mp h₂
  rw [add_min] at hu
  obtain ⟨ht,hx⟩ := lt_min_iff.mp hu
  refine ⟨x,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans_lt h₁
  · exact_mod_cast (show (x:ℝ) ≤ 2 by linarith)
  · exact_mod_cast hx.le
  rw [abs_of_pos (sub_pos.mpr h₁)]
  linarith

/-- Record the constant value on each cell to arbitrary accuracy. -/
private theorem cells {u : ℕ → ℚ} {F : ℝ → ℝ} (hε : 0 < ε)
    (hu : StrictAnti u) (hu' : ∀ i, u i ≤ 1) (hl : ∀ i, l < u i) (hl' : 0 < l)
    (hb : ∀ t ≤ (u 0:ℝ), 1 ≤ F t ∧ F t < 1 + min 1 (e:ℝ))
    (hc : ∀ i t, (u (i+1):ℝ) < t → t ≤ (u i:ℝ) → F t = F (u i))
    (i m : ℕ) (ht : ∀ t ≤ (u (i+m):ℝ), |1 - F t| < ε) :
    ∃ Q : Code, valid Q (u i) ∧ l < cut Q (u i) ∧ small Q e ∧
      ∀ t ≤ (u i:ℝ), |X Q t - F t| < ε := by
  induction m generalizing i with
  | zero =>
    exact ⟨[],valid_nil.mpr ⟨hl'.trans (hl i),hu' i⟩,hl i,rfl,ht⟩
  | succ m ih =>
    obtain ⟨Q,hq,hq',hs,ha⟩ := ih (i+1) (by rw [show i+1+m = i+(m+1) by omega]; exact ht)
    have hb' := hb (u i) (Rat.cast_le.mpr (hu.antitone (Nat.zero_le _)))
    obtain ⟨x,hx,h₂,he,hd⟩ := step_approx hε hb'.1 hb'.2
    refine ⟨(u (i+1),x)::Q,valid_cons.mpr ⟨⟨hu (Nat.lt_succ_self _),hu' i,hx,h₂⟩,hq⟩,
      hq',by simp [small,he,hs],fun t ht => ?_⟩
    rw [X]
    split
    · rename_i hlt
      rw [hc i t hlt ht]
      exact hd
    exact ha _ (by order)

variable {h : valid P 1} {S : Samples (initial h)} {u : ℕ → ℚ} {τ b : ℕ → ℝ}

structure Partition (S : Samples (initial h)) (u : ℕ → ℚ) (l : ℚ) : Prop where
  start : u 0 = cut P 1
  cuts : ∀ j, (S.p j:ℝ) = u (j+1)
  lo : ∀ j, l < u j

namespace Partition
variable (hp : Partition S u l)
include hp

theorem anti : StrictAnti u := by
  apply strictAnti_nat_of_succ_lt
  rintro (_|i)
  · rw [hp.start,← Rat.cast_lt (K := ℝ),← hp.cuts]
    exact NNReal.coe_lt_coe.mpr (S.cut_lt _)
  rw [← Rat.cast_lt (K := ℝ),← hp.cuts,← hp.cuts]
  exact NNReal.coe_lt_coe.mpr (S.cut_anti (Nat.lt_succ_self _))

theorem le (i : ℕ) : u i ≤ 1 := (hp.anti.antitone (Nat.zero_le i)).trans
  (hp.start ▸ (bounds h).2.1)

theorem atom {t : ℝ} (ht : t ≤ u 0) : (initial h).X t = 1 := by
  rw [hp.start] at ht
  exact ((initial h).atom t (ht.trans (NNReal.coe_le_coe.mpr (initial h).le))).mpr ht

theorem interval (τ b : ℕ → ℝ) (i : ℕ) (t : ℝ) (ht : (u (i+1):ℝ) < t) (ht' : t ≤ u i) :
    S.full τ b t = S.full τ b (u i) := by
  have hu := (Rat.cast_le (K := ℝ)).mpr (hp.anti.antitone (Nat.zero_le i))
  rw [Samples.full,Samples.full,hp.atom hu,hp.atom (ht'.trans hu)]
  congr 1
  refine tsum_congr fun j => ?_
  have hu' : (u i:ℝ) ≤ (initial h).p := by rw [hp.start] at hu; exact hu
  rcases lt_or_ge j i with hj | hj
  · have hl : (u i:ℝ) ≤ S.p j := by
      rw [hp.cuts]
      exact Rat.cast_le.mpr (hp.anti.antitone hj)
    rw [S.flag_zero j hl,S.flag_zero j (ht'.trans hl)]
  · have hl : (S.p j:ℝ) < t := by
      rw [hp.cuts]
      exact lt_of_le_of_lt (Rat.cast_le.mpr (hp.anti.antitone (Nat.succ_le_succ hj))) ht
    rw [S.flag_one j hl (ht'.trans hu'),S.flag_one j (hl.trans_le ht') hu']

theorem approximate (hl : reserve ≤ l) (hl' : cut P 1 - e ≤ l)
    (hτ : ∀ j, 0 < τ j) (hs : Summable τ)
    (htotal : 3 * ∑' j, τ j < min 1 (e:ℝ)) (hb : b ∈ enlargedCube ℕ) (hε : 0 < ε) :
    ∃ Q : Code, Extends P Q e ∧ ∀ t ≤ (1:ℝ), |X (P ++ Q) t - S.full τ b t| < ε := by
  have ht : Tendsto (fun m => 3 * ∑' j, τ (j+m)) atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add τ).const_mul 3
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have htail (t : ℝ) (ht : t ≤ (u (0+m):ℝ)) : |1-S.full τ b t| < ε := by
    rw [zero_add] at ht
    have hz : (∑ j ∈ Finset.range m, τ j * b j * S.flag j t) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hu : t ≤ S.p j := by
        rw [hp.cuts]
        exact ht.trans (Rat.cast_le.mpr (hp.anti.antitone (Finset.mem_range.mp hj)))
      rw [S.flag_zero _ hu,mul_zero]
    have hu := ht.trans (Rat.cast_le.mpr (hp.anti.antitone (Nat.zero_le m)))
    rw [Samples.full,hp.atom hu,← (S.term_summable hτ hs hb t).sum_add_tsum_nat_add m,hz,zero_add]
    have hh := S.tail_bound hτ hs hb m t
    rw [abs_lt]
    constructor <;> linarith [hh.1,hh.2]
  have hb' (t : ℝ) (ht : t ≤ (u 0:ℝ)) :
      1 ≤ S.full τ b t ∧ S.full τ b t < 1 + min 1 (e:ℝ) := by
    have hv := S.full_range hτ hs hb t
    rw [hp.atom ht] at hv
    exact ⟨hv.1,hv.2.trans_lt (add_lt_add_right htotal _)⟩
  obtain ⟨Q,hq,hq',hsmall,happrox⟩ := cells hε hp.anti hp.le hp.lo
    (reserve_pos.trans_le hl) hb' (hp.interval τ b) 0 m htail
  rw [hp.start] at hq hq' happrox
  refine ⟨Q,⟨hq,hl.trans_lt hq',by linarith,hsmall⟩,fun t ht => ?_⟩
  rw [X_append h Q (by simpa using ht)]
  split
  · rename_i hlt
    have hz (j : ℕ) : S.flag j t = 0 :=
      indicator_of_notMem (fun hmem => hlt.not_ge hmem.2) _
    rw [Samples.full]
    have ht0 : (∑' j, τ j * b j * S.flag j t) = 0 := by simp only [hz,mul_zero,tsum_zero]
    rw [ht0,add_zero]
    simpa [initial] using hε
  exact happrox t (by order)

end Partition
end ProofAtlas.FPP.Exclusion

module

public import ProofAtlas.FPP.StageRows
public import ProofAtlas.FPP.AtomNet

/-! # Certifying a positive distance between a stage and all bounded k-atom samples -/

@[expose] public section

open Filter Topology ProofAtlas.FPP.Lattice

namespace ProofAtlas.FPP.Exclusion

open Interpolation Rounding Atoms

variable {k n : ℕ} {P : Code} {δ δ' : ℚ} {Y : Fin (2*k) → ℚ × ℚ}

def Gap (k : ℕ) (P : Code) (δ : ℚ) (Y : Fin (2*k) → ℚ × ℚ) : Prop :=
  (∀ i, max |(Y i).1| |(Y i).2| = 1) ∧
  ∀ z ∈ boundedData k k (castPoint ∘ Y),
    (δ:ℝ) ≤ dist (fun i => lawTime (edgeLaw (X P)) (castPoint (Y i))) z

/-- Search the mesh at level n+1 for an exact representation of the stage.
The rational discrepancy must cover both approximation errors. -/
def GapTest (k : ℕ) (P : Code) (δ : ℚ) (Y : Fin (2*k) → ℚ × ℚ) (n : ℕ) : Bool :=
  decide ((∀ i, max |(Y i).1| |(Y i).2| = 1) ∧
    ∃ c ∈ enumerate (n+1), Represents P c ∧
    ∀ y ∈ net k Y n, ∃ i, δ + (2 * errorRat n + netError k n) <
      |2 * rationalEval c (Y i) - y i|)

private theorem unit_cast (hY : ∀ i, max |(Y i).1| |(Y i).2| = 1) (i : Fin (2*k)) :
    ‖castPoint (Y i)‖ = 1 := by
  rw [castPoint,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  dsimp
  exact_mod_cast hY i

private theorem discrepancy (hp : valid P 1) (hY : ∀ i, max |(Y i).1| |(Y i).2| = 1)
    (c : {c // c ∈ enumerate (n+1)}) (hc : Represents P c.val)
    {y : Fin (2*k) → ℚ} {z : Fin (2*k) → ℝ}
    (hy : dist (fun i => (y i:ℝ)) z ≤ netError k n) (i : Fin (2*k)) :
    |((|2 * rationalEval c.val (Y i) - y i|:ℚ):ℝ) -
      dist (lawTime (edgeLaw (X P)) (castPoint (Y i))) (z i)| ≤
      ↑(2 * errorRat n + netError k n : ℚ) := by
  have he := represents_error hp (Nat.succ_pos n) c hc (hY i)
  rw [Rat.cast_abs,Rat.cast_sub,Real.dist_eq,Rat.cast_add,Rat.cast_mul (2:ℚ) (errorRat n),Rat.cast_ofNat]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact add_le_add he (by rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ i).trans hy)

theorem gap_sound (hk : 0 < k) (hp : valid P 1) (h : GapTest k P δ Y n) :
    Gap k P δ Y := by
  obtain ⟨hY,c,hc,hr,hg⟩ := of_decide_eq_true h
  refine ⟨hY,fun z hz => ?_⟩
  obtain ⟨y,hy,he⟩ := net_covers hk (unit_cast hY) n z hz
  obtain ⟨i,hi⟩ := hg y hy
  have hd := (abs_le.mp (discrepancy hp hY ⟨c,hc⟩ hr he i)).2
  have hi' := Rat.cast_lt (K := ℝ) |>.mpr hi
  rw [Rat.cast_add] at hi'
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  linarith only [hd,hi']

theorem gap_complete (hk : 0 < k) (hp : valid P 1) (h : Gap k P δ Y) (hl : δ' < δ) :
    ∃ n, GapTest k P δ' Y n := by
  have ht : Tendsto (fun n => (δ':ℝ) + 2 * ↑(2 * errorRat n + netError k n : ℚ))
      atTop (𝓝 (δ':ℝ)) := by
    simpa using (((errorRat_tendsto.const_mul 2).add (netError_tendsto k)).const_mul 2).const_add
      (δ':ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (Rat.cast_lt.mpr hl)))
  obtain ⟨m,hm,hm',c,hc,hr⟩ := realize hp (N+1)
  cases m with
  | zero => omega
  | succ n =>
    have hn : (δ':ℝ) + 2 * ↑(2 * errorRat n + netError k n : ℚ) < (δ:ℝ) :=
      hN n (Nat.succ_le_succ_iff.mp hm)
    refine ⟨n,decide_eq_true ⟨h.1,c,hc,hr,fun y hy => ?_⟩⟩
    obtain ⟨z,hz,he⟩ := net_witness hk (unit_cast h.1) n y hy
    have : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
    have hl' := hn.trans_le (h.2 z hz)
    rw [← not_le,dist_pi_le_iff',not_forall] at hl'
    obtain ⟨i,hi⟩ := hl'
    refine ⟨i,Rat.cast_lt (K := ℝ) |>.mp ?_⟩
    rw [Rat.cast_add]
    have hd := (abs_le.mp (discrepancy hp h.1 ⟨c,hc⟩ hr he i)).1
    linarith only [hd,lt_of_not_ge hi]

end ProofAtlas.FPP.Exclusion

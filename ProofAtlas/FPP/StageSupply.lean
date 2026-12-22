module

public import ProofAtlas.FPP.StageProfile
public import ProofAtlas.FPP.StageSearch
public import ProofAtlas.FPP.StageCuts

/-!
# A local supply of rational witnesses

Every sufficiently large atom at one allows a perturbation of arbitrarily
small mass and arbitrarily small height, with rational values and a
strictly positive gap from all bounded k-atom gauge data. This proves
termination of the deterministic search.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation

/-- Normalize the rational direction by its sup norm. -/
def horizontal (q : ℚ) : ℚ × ℚ := (1,(1-q)/(1+q))

private theorem horizontal_norm {q : ℚ} (h : (q:ℝ) ∈ Icc (0:ℝ) 1) :
    max |(horizontal q).1| |(horizontal q).2| = 1 := by
  have h₀ : 0 ≤ q := by exact_mod_cast h.1
  have h₁ : q ≤ 1 := by exact_mod_cast h.2
  simp only [horizontal,abs_one]
  apply max_eq_left
  have hp : 0 < 1+q := by positivity
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) hp.le),div_le_one hp]
  linarith

private theorem horizontal_time (ν : AdmissibleLaw) {q : ℚ}
    (h : (q:ℝ) ∈ Icc (0:ℝ) 1) :
    lawTime ν (Atoms.castPoint (horizontal q)) =
      (2/(1+(q:ℝ))) * lawTime ν (diamondPoint q) := by
  have hp : 0 < 1+(q:ℝ) := by linarith [h.1]
  have he : Atoms.castPoint (horizontal q) = (2/(1+(q:ℝ))) • diamondPoint q := by
    ext <;> simp [Atoms.castPoint,horizontal,diamondPoint]; field_simp
  rw [he,lawTime_smul,abs_of_pos (by positivity : 0 < 2/(1+(q:ℝ)))]

/-- An open family of target values in the normalized directions. -/
private theorem avoid {k : ℕ} (hk : 0 < k) (Y : Fin (2*k) → Plane)
    {c a : ℕ → ℝ} (hc : ∀ j, 0 < c j) (ha : ∀ j, 0 < a j) :
    ∃ z ∈ targetCube ℕ,
      (fun i : Fin (2*k) => c i * (1 + a i * z i)) ∉ boundedData k k Y := by
  let U := Set.pi univ fun i : Fin (2*k) => {x : ℝ | (x / c i - 1) / a i ∈ Ioo (5/4:ℝ) (7/4)}
  have ho : IsOpen U := by
    apply isOpen_set_pi (finite_univ)
    intro i _
    exact isOpen_Ioo.preimage (show Continuous (fun x : ℝ => (x / c i - 1) / a i) by fun_prop)
  have hu : U.Nonempty := by
    refine ⟨fun i => c i * (1 + a i * (3/2)),fun i _ => ?_⟩
    change (c i * (1 + a i * (3/2)) / c i - 1) / a i ∈ Ioo (5/4:ℝ) (7/4)
    rw [mul_div_cancel_left₀ _ (hc i).ne',add_sub_cancel_left,mul_div_cancel_left₀ _ (ha i).ne']
    norm_num
  obtain ⟨y,hy,hh⟩ := (dense_compl_boundedData (by omega : 2*k-1 < 2*k) k Y).inter_open_nonempty
    U ho hu
  let z : ℕ → ℝ := fun j => if hj : j < 2*k then (y ⟨j,hj⟩ / c j - 1) / a j else 3/2
  have hz (j : ℕ) : z j ∈ Icc (5/4:ℝ) (7/4) := by
    unfold z
    split
    · rename_i hj
      exact Ioo_subset_Icc_self (hy ⟨j,hj⟩ (mem_univ _))
    norm_num
  refine ⟨z,⟨fun j => (hz j).1,fun j => (hz j).2⟩,?_⟩
  have he : (fun i : Fin (2*k) => c i * (1+a i*z i)) = y := by
    funext i
    simp only [z,dite_eq_left i.isLt,Fin.eta]
    rw [mul_div_cancel₀ _ (ha i).ne',add_sub_cancel,mul_div_cancel₀ _ (hc i).ne']
  rw [he]
  exact hh

theorem local_separation (s : State) {k : ℕ} (hk : 0 < k) :
    ∃ (Q : Code) (Y : Fin (2*k) → ℚ × ℚ),
      Extends s.code Q s.budget ∧ (∀ i, max |(Y i).1| |(Y i).2| = 1) ∧
      (fun i => lawTime (edgeLaw (X (s.code ++ Q))) (Atoms.castPoint (Y i))) ∉
        boundedData k k (Atoms.castPoint ∘ Y) := by
  let l := max reserve (cut s.code 1 - s.budget)
  have hl : reserve ≤ l := le_max_left _ _
  have hl' : cut s.code 1 - s.budget ≤ l := le_max_right _ _
  have hu : l < cut s.code 1 := max_lt s.room (sub_lt_self _ s.pos)
  obtain ⟨S,v,u,he,hp⟩ := partition_exists s.ok hl hu
  let Y := fun i : Fin (2*k) => horizontal (v i)
  have hv (j : ℕ) : (v j:ℝ) ∈ Icc (0:ℝ) 1 := (he j) ▸ S.mem j
  have hy (i : Fin (2*k)) : max |(Y i).1| |(Y i).2| = 1 := horizontal_norm (hv _)
  obtain ⟨τ,a,hτ,hs,hsmall,ha,hfit⟩ := S.fit ((Rat.cast_pos (K := ℝ)).mpr s.pos)
  let c (j : ℕ) := 2/(1+(v j:ℝ))
  have hc (j : ℕ) : 0 < c j := div_pos (by norm_num) (by linarith [(hv j).1])
  obtain ⟨z,hz,hz'⟩ := avoid hk (Atoms.castPoint ∘ Y) hc ha
  obtain ⟨b,hb,hb'⟩ := hfit z hz
  let F := S.full τ b
  let K := boundedData k k (Atoms.castPoint ∘ Y)
  have hK : IsClosed K := (boundedData_compact k (Nat.cast_pos.mpr hk) _).isClosed
  have hv' : (fun i => lawTime (edgeLaw F) (Atoms.castPoint (Y i))) ∈ Kᶜ := by
    have heq : (fun i => lawTime (edgeLaw F) (Atoms.castPoint (Y i))) =
        (fun i : Fin (2*k) => c i * (1+a i*z i)) := by
      funext i
      rw [horizontal_time _ (hv i)]
      have hx := hb' i.val
      rw [he i.val] at hx
      exact congrArg (c i * ·) hx
    rw [heq]
    exact hz'
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl _ hv'
  obtain ⟨Q,hQ,happ⟩ := hp.approximate hl hl' hτ hs hsmall (cube_le hb)
    (by positivity : 0 < r/8)
  have hP := valid_append s.ok hQ.1
  refine ⟨Q,Y,hQ,hy,hball ?_⟩
  have huF (t : ℝ) (_ : t ≤ 1) : F t ≤ 2 := by
    by_cases ht : t ≤ ((initial s.ok).p:ℝ)
    · have h₁ := S.full_range hτ hs (cube_le hb) t
      have he' := ((initial s.ok).atom t (ht.trans
        (NNReal.coe_le_coe.mpr (initial s.ok).le))).mpr ht
      rw [he'] at h₁
      exact h₁.2.trans (by linarith [(lt_min_iff.mp hsmall).1])
    have hz' (j : ℕ) : S.flag j t = 0 := indicator_of_notMem (fun h => ht h.2) _
    have ht0 : (∑' j, τ j * b j * S.flag j t) = 0 := by simp only [hz',mul_zero,tsum_zero]
    unfold F
    rw [Samples.full,ht0,add_zero]
    exact ((initial s.ok).bound t).2
  apply lt_of_le_of_lt (profile_close (X_bounded hP) (S.full_bounded hτ hs (cube_le hb))
    (fun t _ => (X_bound hP t).2) huF (show 0 ≤ r/8 by positivity)
    (fun t ht => (happ t ht).le) hy)
  linarith

theorem supply : Supply := by
  intro s k hk
  obtain ⟨Q,Y,hQ,hy,hg⟩ := local_separation s hk
  have hK := (boundedData_compact k (Nat.cast_pos.mpr hk) (Atoms.castPoint ∘ Y)).isClosed
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl _ hg
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn hr
  refine ⟨Q,δ,Y,hQ,Rat.cast_pos.mp hδ,hy,fun z hz => hδ'.le.trans ?_⟩
  rw [dist_comm]
  exact le_of_not_gt fun h => hball h hz

end ProofAtlas.FPP.Exclusion

module

public import ProofAtlas.FPP.BlockEvent
public import ProofAtlas.FPP.UpperRat

/-! # Decomposing a fast walk at time levels
The cuts are first visits to multiples of the strip depth. Between cuts
a walk can retreat without restriction. A segment of zero excess is
oriented and open. Every other segment has an integer excess of at least
one and a deterministic upper bound on its horizontal position.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

variable {x y z : Vertex} {w : Environment} {l : List Bond}

def TwoCosts (w : Environment) := ∀ e, w e = 1 ∨ w e = 2

theorem twoCosts_ae (p : ℝ≥0) : ∀ᵐ w ∂field (twoPoint p).val, TwoCosts w := by
  let f : (Bond → ℝ) → Environment := fun u ↦ twoWeight p ∘ u
  have hm : Measurable f := measurable_pi_iff.mpr fun _ ↦
    (measurable_twoWeight _).comp (measurable_pi_apply _)
  have he : MeasurableSet {w | TwoCosts w} := by
    rw [show {w | TwoCosts w} = ⋂ e, {w : Environment | w e ∈ ({1,2} : Set ℝ≥0)} by
      ext u; simp [TwoCosts]]
    exact MeasurableSet.iInter fun _ ↦ measurable_pi_apply _ (by simp)
  rw [← (field_law (measurable_twoWeight p) (hasLaw_twoWeight p)).map_eq]
  apply (ae_map_iff hm.aemeasurable he).mpr
  exact ae_of_all _ fun u e ↦ by
    change twoWeight p (u e) = 1 ∨ twoWeight p (u e) = 2
    unfold twoWeight
    split <;> simp

theorem time_step (h : taxicab x y = 1) : time y ≤ time x + 1 ∧ y.1 ≤ x.1 + 1 := by
  unfold taxicab at h
  unfold time
  omega

theorem route_cost (h : Route univ x y l) (hw : TwoCosts w) :
    ∃ d : ℕ, (l.map w).sum = d ∧ time y ≤ time x + d ∧ y.1 ≤ x.1 + d ∧
      (time y = time x + d → Reach w x y) := by
  induction h with
  | stay => exact ⟨0,by simp,by simp,by simp,fun _ ↦ Reach.refl⟩
  | @snoc y z l p hz hd ih =>
    obtain ⟨d,hcost,ht,hx,hopen⟩ := ih
    have hs := time_step hd
    rcases hw s(y,z) with h₁ | h₂
    · refine ⟨d+1,by simp [h₁,hcost,add_comm], by omega, by omega, fun h ↦ ?_⟩
      exact (hopen (by omega)).step hd (by omega) h₁
    · exact ⟨d+2,by simp [h₂,hcost,add_comm], by omega, by omega, by omega⟩

theorem cut_time {n : ℕ} (h : Route univ x y l) (hx : time x ≤ n) (hy : n ≤ time y) :
    ∃ z p r, time z = n ∧ Route univ x z p ∧ Route univ z y r ∧ l = r ++ p := by
  induction h with
  | stay h => exact ⟨x,[],[],le_antisymm hx hy,.stay h,.stay h,rfl⟩
  | @snoc y z l p hz hd ih =>
    by_cases h₁ : n ≤ time y
    · obtain ⟨u,p',r,hu,hp,hr,rfl⟩ := ih h₁
      exact ⟨u,p',s(y,z)::r,hu,hp,hr.snoc hz hd,rfl⟩
    have hs := time_step hd
    exact ⟨z,s(y,z)::l,[],by omega,p.snoc hz hd,.stay hz,rfl⟩

theorem shift_route (h : Route univ x y l) (w : Environment) (a : Vertex) :
    ∃ r, Route univ (x-a) (y-a) r ∧ (r.map (shift a w)).sum = (l.map w).sum := by
  induction h with
  | stay => exact ⟨[],.stay (mem_univ _),rfl⟩
  | @snoc y z l p hz hd ih =>
    obtain ⟨r,pr,hr⟩ := ih
    have hstep : taxicab (y-a) (z-a) = 1 := by
      simp only [taxicab,Prod.fst_sub,Prod.snd_sub] at hd ⊢
      omega
    have hval : shift a w s(y-a,z-a) = w s(y,z) := by
      change w s(a+(y-a),a+(z-a)) = w s(y,z)
      simp
    exact ⟨_,pr.snoc (mem_univ _) hstep, by simp [hr,hval]⟩

theorem route_fast (hw : TwoCosts w) {n m k : ℕ} (B : ℕ) {q : ℤ}
    (h : Route univ x y l) (hx : time x = 0) (hx' : x.1 ≤ 0)
    (hy : time y = ↑(n*m : ℕ)) (hy' : q ≤ y.1)
    (hc : (l.map w).sum ≤ ↑(n*m+k : ℕ)) : w ∈ fast n B m k q := by
  induction m generalizing k q x y l w with
  | zero =>
    obtain ⟨d,hd,_,hd',_⟩ := route_cost h hw
    have hle := Nat.cast_le (α := ℝ≥0) |>.mp (hd.ge.trans hc)
    rw [fast]
    change q ≤ (k : ℤ)
    omega
  | succ m ih =>
    rw [Nat.mul_succ] at hy hc
    obtain ⟨u,p,r,hu,hp,hr,rfl⟩ := cut_time (n := n) h (by omega) (by omega)
    obtain ⟨d,hd,ht,hpos,hopen⟩ := route_cost hp hw
    have hcost : (r.map w).sum + d ≤ ↑(n*m+n+k : ℕ) := by
      simpa only [List.map_append,List.sum_append,hd] using hc
    have hsplit (e : ℕ) (he : d = n + e) (hk : e ≤ k) (i : ℤ) (hi : u.1 ≤ i) :
        shift (base n i) w ∈ fast n B m (k-e) (q-i) := by
      obtain ⟨r',hr',hc'⟩ := shift_route hr w (base n i)
      have hs : TwoCosts (shift (base n i) w) := fun _ ↦ hw _
      refine ih hs hr' ?_ ?_ ?_ ?_ ?_
      · simp only [time,base,Prod.fst_sub,Prod.snd_sub] at hu ⊢
        omega
      · simp [base,hi]
      · simp only [time,base,Prod.fst_sub,Prod.snd_sub] at hy ⊢
        omega
      · simp [base,hy']
      · rw [hc']
        apply le_of_add_le_add_right (a := (d : ℝ≥0))
        rw [← Nat.cast_add]
        exact hcost.trans_eq (by congr 1; omega)
    rw [fast]
    rcases eq_or_ne d n with hdn | hdn
    · have hreach := hopen (by omega)
      have hb := reach_le_right B hreach hx hx' hu
      exact Or.inl (mem_biUnion (right_mem n B w) ⟨rfl,by
        simpa using hsplit 0 (by omega) (Nat.zero_le _) (right n B w) hb⟩)
    · have hne : 0 < d-n := by omega
      have hdk : d - n ≤ k := by
        have hle : (n*m : ℕ) ≤ (r.map w).sum := by
          obtain ⟨j,hj,hj',_⟩ := route_cost hr hw
          rw [hj,Nat.cast_le]
          omega
        have hle' := (add_le_add_left hle (d : ℝ≥0)).trans hcost
        rw [← Nat.cast_add, Nat.cast_le] at hle'
        omega
      exact Or.inr (mem_biUnion (Finset.mem_Icc.mpr ⟨hne,hdk⟩)
        (hsplit (d-n) (by omega) hdk _ (by omega)))

theorem travel_fast (hw : TwoCosts w) {n m k : ℕ} (B : ℕ) {q : ℤ}
    (hy : time y = ↑(n*m : ℕ)) (hy' : q ≤ y.1)
    (hc : travel y w < ↑(n*m+k : ℕ)) : w ∈ fast n B m k q := by
  have hc' : passageTime y w < ↑(n*m+k : ℕ) := by exact_mod_cast hc
  obtain ⟨t,⟨D,hD⟩,ht⟩ := exists_lt_of_csInf_lt (costSet_nonempty _ _) hc'
  obtain ⟨r,hr,he⟩ := Rounding.trip_to_route hD
  exact route_fast hw B (hr.enlarge (subset_univ _)) rfl le_rfl hy hy' (he.le.trans ht.le)

end Oriented

end ProofAtlas.FPP.Lattice

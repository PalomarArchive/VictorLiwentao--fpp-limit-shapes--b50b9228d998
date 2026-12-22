module

public import ProofAtlas.FPP.DirectedIntersection
public import ProofAtlas.FPP.RightLimit

/-! # A chain of open oriented paths close to a prescribed slope -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented

def Tube (n k m : ℕ) (w : Environment) : Prop :=
  ∃ f : ℕ → Vertex, (∀ i : ℕ, i ≤ m →
    time (f i) = 8*n*i ∧ |(f i).1 - (4*(n:ℤ)+4*k)*i| ≤ (k:ℤ)) ∧
    (∀ i : ℕ, i < m → Reach w (f i) (f (i+1)))

variable {n k m : ℕ} {x y : Vertex} {w v : Environment}

theorem Tube.witness (h : Tube n k m w) :
    ∃ S : Finset Bond, (∀ e ∈ S, w e = 1) ∧ ∀ v : Environment, (∀ e ∈ S, v e = 1) → Tube n k m v := by
  classical
  obtain ⟨f,hf,hr⟩ := h
  choose S hs hp using fun i : Fin m => (hr i i.isLt).witness
  refine ⟨Finset.univ.biUnion S,fun e he => ?_,fun v hv => ⟨f,hf,fun i hi => ?_⟩⟩
  · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact hs i e he
  · exact hp ⟨i,hi⟩ v fun e he => hv e (Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩)

theorem tube_measurable (n k m : ℕ) : MeasurableSet {w | Tube n k m w} := by
  let P (S : Finset Bond) := ∀ v : Environment, (∀ e ∈ S, v e = 1) → Tube n k m v
  rw [show {w | Tube n k m w} = ⋃ S : Finset Bond, ⋃ _ : P S,
      ⋂ e ∈ S, {w : Environment | w e = 1} by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
    exact ⟨fun h => let ⟨S,hs,hp⟩ := h.witness; ⟨S,hp,hs⟩,
      fun ⟨_,hp,hs⟩ => hp _ hs⟩]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurable_pi_apply _ (measurableSet_singleton _)

theorem Reach.in_box (h : Reach w x y) (hx : radius x ≤ n) (hy : radius y ≤ n)
    (he : EqOn w v (boxEdges n)) : Reach v x y := by
  induction h with
  | refl => exact .refl
  | @step p q h hd ht ho ih =>
    have hp : radius p ≤ n := by
      have hh := h.coordinates
      unfold radius at hx hy ⊢
      unfold time at ht
      unfold taxicab at hd
      omega
    have hm : s(p,q) ∈ boxEdges n := ⟨p,q,hp,hy,hd,rfl⟩
    exact (ih hp).step hd ht ((he hm).symm.trans ho)

theorem tube_radius (hk : k ≤ n) {i : ℕ} (hi : i ≤ m)
    (hx : time x = 8*n*i ∧ |x.1 - (4*(n:ℤ)+4*k)*i| ≤ (k:ℤ)) :
    radius x ≤ (8*m+2)*n := by
  have h := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ n by exact_mod_cast hk)
    (Int.natCast_nonneg i)
  have h' := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ m by exact_mod_cast hi)
    (Int.natCast_nonneg n)
  have ht := hx.1
  have ha := abs_le.mp hx.2
  unfold time at ht
  have hc : (0:ℤ) ≤ k*i := by positivity
  have hd : (0:ℤ) ≤ n*i := by positivity
  have hb : (0:ℤ) ≤ n := by positivity
  have h₁ : |x.1| ≤ (((8*m+2)*n : ℕ):ℤ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have h₂ : |x.2| ≤ (((8*m+2)*n : ℕ):ℤ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at h₁ h₂
  unfold radius
  omega

theorem Tube.transfer (ht : Tube n k m w) (hk : k ≤ n)
    (h : EqOn w v (boxEdges ((8*m+2)*n))) : Tube n k m v := by
  obtain ⟨f,hf,hr⟩ := ht
  exact ⟨f,hf,fun i hi => (hr i hi).in_box (tube_radius hk hi.le (hf i hi.le))
    (tube_radius hk hi (hf _ hi)) h⟩

theorem tube_congr (hk : k ≤ n) (h : EqOn w v (boxEdges ((8*m+2)*n))) :
    Tube n k m w ↔ Tube n k m v :=
  ⟨fun ht => ht.transfer hk h,fun ht => ht.transfer hk h.symm⟩

theorem Reach.sections (h : Reach w x y) (hx : time x = 0) (hy : time y = 8*n*m) :
    ∃ f : ℕ → Vertex, f m = y ∧ (∀ i : ℕ, i ≤ m → time (f i) = 8*n*i ∧
      Reach w x (f i) ∧ Reach w (f i) y) ∧ ∀ i : ℕ, i < m → Reach w (f i) (f (i+1)) := by
  induction m generalizing y with
  | zero =>
    refine ⟨fun _ => y, rfl,fun i hi => ⟨?_,h,.refl⟩,fun i hi => by omega⟩
    have : i = 0 := by omega
    exact this.symm ▸ hy
  | succ m ih =>
    have ht : (8:ℤ)*n*m ≤ time y := by rw [hy,Nat.cast_succ,mul_add]; omega
    obtain ⟨z,hz,hxz,hzy⟩ := h.splitAt (show time x ≤ 8*n*m by rw [hx]; positivity) ht
    obtain ⟨f,hf,hs,hr⟩ := ih hxz hz
    refine ⟨fun i => if i ≤ m then f i else y, by simp,fun i hi => ?_,fun i hi => ?_⟩
    · by_cases hi' : i ≤ m
      · simp only [ite_eq_left hi']
        exact ⟨(hs i hi').1,(hs i hi').2.1,(hs i hi').2.2.trans hzy⟩
      · obtain rfl : i = m+1 := by omega
        simpa using (show time y = 8*n*((m+1:ℕ):ℤ) ∧ Reach w x y ∧ Reach w y y from
          ⟨hy,h,.refl⟩)
    · simp only [ite_eq_left (show i ≤ m by omega)]
      by_cases hi' : i < m
      · rw [ite_eq_left (show i+1 ≤ m by omega)]
        exact hr i hi'
      · obtain rfl : i = m := by omega
        simpa [hf] using hzy

end ProofAtlas.FPP.Lattice.Oriented

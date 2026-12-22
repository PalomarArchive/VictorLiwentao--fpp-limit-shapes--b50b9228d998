module

public import ProofAtlas.FPP.Junction
public import ProofAtlas.FPP.BlockEvent

/-!
# Changing one time layer of an oriented crossing

If opening the east step from the rightmost site helps, the improvement
is at least the difference between two future half-line processes. The
truncation floor at the intermediate time is chosen so that an artificial
rightmost site can never contribute a positive improvement.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented.Sprinkling

def coin (p u : ℝ≥0) : ℝ≥0 := if u ≤ p then 1 else 2
def sample (p : ℝ≥0) (w : Environment) : Environment := coin p ∘ w
open Classical in
def mixed (p q : ℝ≥0) (t : ℕ) (w : Environment) : Environment :=
  fun e => if e ∈ future t then sample q w e else sample p w e

def edge (t : ℕ) (r : ℤ) : Bond := s(base t r,base (t+1) (r+1))
def slot (p q : ℝ≥0) (t : ℕ) (r : ℤ) : Set Environment :=
  {w | w (edge t r) ∈ Ioc p q}

def gate (p : ℝ≥0) (n t : ℕ) (r : ℤ) : Set Environment :=
  {w | right t n (sample p w) = r}

def endPos (q : ℝ≥0) (n t : ℕ) (r : ℤ) (w : Environment) : ℤ :=
  max 0 (r + right (n-(t+1)) n (shift (base (t+1) r) (sample q w)))

def top (p q : ℝ≥0) (n t : ℕ) (w : Environment) : ℤ :=
  right n 0 (mixed p q t w)

variable {p q : ℝ≥0} {n t : ℕ} {r : ℤ} {x y : Vertex} {w v : Environment}

theorem sample_mono (hpq : p ≤ q) {e : Bond} (h : sample p w e = 1) :
    sample q w e = 1 := by
  change coin p (w e) = 1 at h
  unfold coin at h
  split at h
  · exact ite_eq_left (le_trans ‹_› hpq)
  norm_num at h

theorem carry (h : Reach w x y)
    (f : ∀ u z : Vertex, time x ≤ time u → time z ≤ time y →
      time z = time u + 1 → w s(u,z) = 1 → v s(u,z) = 1) :
    Reach v x y := by
  induction h with
  | refl => exact .refl
  | @step u z h hd ht ho ih =>
    exact (ih fun a b ha hb => f a b ha (by omega)).step hd ht (f u z h.time_le le_rfl ht ho)

theorem past (h : Reach (mixed p q t w) x y) (hy : time y ≤ t) :
    Reach (sample p w) x y := by
  apply carry h
  intro u z _ hz he ho
  simpa only [mixed, ite_eq_right (show s(u,z) ∉ future t from
    fun hh => by have := hh u (Sym2.mem_mk_left ..); omega)] using ho

theorem past' (h : Reach (sample p w) x y) (hy : time y ≤ t) :
    Reach (mixed p q t w) x y := by
  apply carry h
  intro u z _ hz he ho
  rw [mixed, ite_eq_right (show s(u,z) ∉ future t from
    fun hh => by have := hh u (Sym2.mem_mk_left ..); omega)]
  exact ho

theorem later (h : Reach (mixed p q t w) x y) (hx : t ≤ time x) :
    Reach (sample q w) x y := by
  apply carry h
  intro u z hu _ he ho
  have hh : s(u,z) ∈ future t := by
    intro a ha
    rcases Sym2.mem_iff.mp ha with rfl|rfl <;> omega
  simpa only [mixed, ite_eq_left hh] using ho

theorem later' (h : Reach (sample q w) x y) (hx : t ≤ time x) :
    Reach (mixed p q t w) x y := by
  apply carry h
  intro u z hu _ he ho
  have hh : s(u,z) ∈ future t := by
    intro a ha
    rcases Sym2.mem_iff.mp ha with rfl|rfl <;> omega
  exact (ite_eq_left hh).trans ho

theorem top_mono {t' : ℕ} (hpq : p ≤ q) (ht : t ≤ t') :
    top p q n t' w ≤ top p q n t w := by
  unfold top
  rcases right_attained n 0 (mixed p q t' w) with h | ⟨u,z,hu,hu',h,hz,hz'⟩
  · rw [h]
    exact right_floor ..
  rw [← hz']
  refine reach_le_right _ (carry h ?_) hu hu' hz
  intro x y _ _ _ ho
  unfold mixed at ho ⊢
  split at ho
  · rename_i he
    exact (ite_eq_left (show s(x,y) ∈ future t from fun a ha => (Int.ofNat_le.mpr ht).trans
      (he a ha))).trans ho
  split
  · exact sample_mono hpq ho
  exact ho

theorem end_bound (h : Reach (sample q w) x y) (hx : time x = ↑t+1) (hr : x.1 ≤ r)
    (hy : time y = n) : y.1 ≤ endPos q n t r w := by
  have hxy := h.time_le
  have hz := reach_le_right n (n := n-(t+1)) (h.shifted (base (t+1) r))
    (by simp only [time,base,Prod.fst_sub,Prod.snd_sub] at hx ⊢; omega)
    (by simp [base,hr])
    (by simp only [time,base,Prod.fst_sub,Prod.snd_sub] at hx hy hxy ⊢; omega)
  simp only [Prod.fst_sub,base] at hz
  exact le_max_of_le_right (by unfold base; omega)

theorem single (h : Reach w x y) (ht : time y = time x + 1) :
    w s(x,y) = 1 := by
  cases h with
  | refl => omega
  | step h _ he ho => rwa [h.eq_of_time_eq (by omega)]

theorem cut_layer (ht : t < n) (hg : w ∈ gate p n t r)
    (h : Reach (mixed p q (t+1) w) x y) (hx : time x = 0) (hx' : x.1 ≤ 0)
    (hy : time y = n) :
    ∃ z, Reach (sample q w) z y ∧ time z = (t:ℤ)+1 ∧ z.1 ≤ r+1 ∧
      (z.1 = r+1 → w (edge t r) ≤ p) := by
  obtain ⟨z,hz,hxz,hzy⟩ := h.splitAt (t := (t:ℤ)+1) (by omega) (by omega)
  obtain ⟨u,hu,hxu,huz⟩ := hxz.splitAt (t := t) (by omega) (by omega)
  have hpre := past hxz (by omega)
  have hpre' := past hxu (by omega)
  have hb := reach_le_right n hpre' hx hx' hu
  rw [show right t n (sample p w) = r from hg] at hb
  have hc := huz.coordinates
  refine ⟨z,later hzy (by omega),hz,?_,?_⟩
  · unfold time at hu hz
    omega
  intro he
  have hu' : u = base t r := by
    unfold base
    unfold time at hu hz
    exact Prod.ext (by omega) (by omega)
  have hz' : z = base (t+1) (r+1) := by
    unfold base
    unfold time at hz
    exact Prod.ext he (by omega)
  have ho := single (past huz (by omega)) (by omega)
  rw [hu',hz'] at ho
  change coin p (w (edge t r)) = 1 at ho
  unfold coin at ho
  split at ho
  · assumption
  norm_num at ho

theorem top_bound (ht : t < n) (hg : w ∈ gate p n t r) :
    top p q n (t+1) w ≤ endPos q n t (r+1) w ∧
    (w ∈ slot p q t r → top p q n (t+1) w ≤ endPos q n t r w) := by
  unfold top
  rcases right_attained n 0 (mixed p q (t+1) w) with h | ⟨x,y,hx,hx',h,hy,hy'⟩
  · rw [h]
    simp [endPos]
  obtain ⟨z,hzy,hz,hz',he⟩ := cut_layer ht hg h hx hx' hy
  rw [← hy']
  exact ⟨end_bound hzy hz hz' hy, fun hw =>
    end_bound hzy hz (by have hn : z.1 ≠ r+1 := fun e => hw.1.not_ge (he e); omega) hy⟩

theorem top_gain (ht : t < n) (hpq : p ≤ q) (hg : w ∈ gate p n t r)
    (hs : w ∈ slot p q t r) :
    endPos q n t (r+1) w - endPos q n t r w ≤ top p q n t w - top p q n (t+1) w := by
  have hmono := top_mono (n := n) (w := w) hpq (show t ≤ t+1 by omega)
  by_cases he : endPos q n t (r+1) w ≤ endPos q n t r w
  · omega
  have hle := (top_bound ht hg).2 hs
  have htgt : endPos q n t (r+1) w ≤ top p q n t w := by
    let a := base (t+1) (r+1)
    have hm : r ≤ t := by
      rw [← show right t n (sample p w) = r from hg]
      exact right_le ..
    have hp : 0 < r+1 + right (n-(t+1)) n (shift a (sample q w)) := by
      unfold endPos at he
      unfold a
      omega
    have hr : -(n:ℤ) < r := by
      have := right_le (n-(t+1)) n (shift a (sample q w))
      omega
    have hg' : right t n (sample p w) = r := hg
    rcases right_attained t n (sample p w) with h | ⟨x,u,hx,hx',h,hu,hu'⟩
    · omega
    have hu'' : u = base t r := by
      unfold base
      unfold time at hu
      exact Prod.ext (by omega) (by omega)
    rw [hu''] at h
    have hstep : Reach (mixed p q t w) x a := by
      apply (past' h (time_base ..).le).step
      · simp only [a,base,taxicab]; omega
      · simp [a]
      · have hmem : edge t r ∈ future t := by
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
        change mixed p q t w (edge t r) = 1
        rw [mixed, ite_eq_left hmem]
        exact ite_eq_left hs.2
    rcases right_attained (n-(t+1)) n (shift a (sample q w)) with h | ⟨x',y,hx₀,hx₁,hh,hy,hy'⟩
    · omega
    have hy₀ : time (a+y) = n := by rw [time_add,hy]; simp only [a,time_base]; omega
    have hx₂ : time (a+x') = (t:ℤ)+1 := by rw [time_add,hx₀]; simp [a]
    have hh' := hh.unshift
    have hz : (a+y).1 = endPos q n t (r+1) w := by
      rw [Prod.fst_add,hy']
      change r+1 + _ = max 0 (r+1 + right (n-(t+1)) n (shift a (sample q w)))
      exact (max_eq_right hp.le).symm
    have hzero : x'.1 = 0 := by
      by_contra hn
      have hh₀ := end_bound hh' hx₂ (r := r)
        (by rw [Prod.fst_add]; change r+1+x'.1 ≤ r; omega) hy₀
      exact he (hz ▸ hh₀)
    have hxz : x' = 0 := by unfold time at hx₀; exact Prod.ext hzero (by simp; omega)
    rw [hxz, add_zero] at hh'
    rw [← hz]
    exact reach_le_right _ (hstep.trans (later' hh' (by simp [a]))) hx hx' hy₀
  omega

end ProofAtlas.FPP.Lattice.Oriented.Sprinkling

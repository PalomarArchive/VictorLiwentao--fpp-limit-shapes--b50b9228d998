module

public import ProofAtlas.FPP.MeshColor
public import ProofAtlas.FPP.Contour
public import ProofAtlas.FPP.LongForward

/-!
# From a chain of good blocks to contact

The worst drift per period is twice the difference between the central
offset and k, in signed coordinates. A strict margin absorbs the bounded
start and the final tick along a reflected path.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Oriented.Mesh
open MeasureTheory Set

variable {d : Mesh} {w : Environment} {z : Vertex}

def Alive (d : Mesh) : Set Environment :=
  {w | ∀ M : ℕ, ∃ z, GoodReach (fun u => w ∈ d.Good (d.center u)) z ∧ time z = M}

theorem reach_ready (h : GoodReach (fun u => w ∈ d.Good (d.center u)) z) :
    d.Ready w (d.center z) ∧ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  induction h with
  | zero => simpa [center_zero] using d.start w
  | @east z hz hg ih =>
    rw [center_east]
    exact ⟨advance ih.1 hg (by simp), add_nonneg ih.2.1 (by decide), by simpa using ih.2.2⟩
  | @north z hz hg ih =>
    rw [center_north]
    exact ⟨advance ih.1 hg (by simp), by simpa using ih.2.1, add_nonneg ih.2.2 (by decide)⟩

theorem block_at (h : w ∈ d.Alive) (M : ℕ) :
    ∃ z, GoodReach (fun u => w ∈ d.Good (d.center u)) z ∧
      w ∈ d.Good (d.center z) ∧ time z = M := by
  obtain ⟨_, hz, ht⟩ := h (M+1)
  cases hz with
  | zero => simp [time] at ht; omega
  | east hz hg | north hz hg =>
    refine ⟨_,hz,hg,?_⟩
    simp only [time, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one] at ht ⊢
    omega

theorem late_endpoint (h : w ∈ d.Alive) (M : ℕ) :
    ∃ x y : Vertex, |x.1| ≤ d.k ∧ time x = 0 ∧ time y = d.period * M + 8*(d.n:ℤ) ∧
    2*(d.drift-d.k)*M - 10*(d.k:ℤ) ≤ 2*y.1-time y ∧ 0 ≤ y.2 ∧ Reach w x y := by
  obtain ⟨z,hz,hg,ht⟩ := block_at h M
  obtain ⟨hr,hx,hy⟩ := reach_ready hz
  obtain ⟨f,hf⟩ := exists_left hg
  obtain ⟨x,ha,ha',hp⟩ := hr f hf
  obtain ⟨ht',hb⟩ := hf.1 1 (by decide)
  rw [time_center,ht,Nat.cast_one,mul_one] at ht'
  refine ⟨x,f 1,ha',ha,ht',?_,?_,hp⟩
  · rw [center_first,ht,abs_le,Nat.cast_one,mul_one] at hb
    have hu : (d.k:ℤ)*(z.1-z.2) ≥ -(d.k:ℤ)*M := by
      have hi : -(M:ℤ) ≤ z.1-z.2 := by unfold time at ht; omega
      linarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg d.k)]
    rw [ht',period]
    linarith only [hu,hb.1]
  rw [center_first, ht, abs_le, Nat.cast_one, mul_one] at hb
  have hu : (d.k:ℤ)*(z.1-z.2) ≤ (d.k:ℤ)*M :=
    mul_le_mul_of_nonneg_left (by unfold time at ht; omega) (Int.natCast_nonneg _)
  have hv : d.drift + (d.k:ℤ) ≤ 4*d.n*(d.q+4:ℤ) := by
    have hkn : (d.k:ℤ) ≤ d.n := by exact_mod_cast d.hkn
    unfold drift
    nlinarith
  rw [time, period] at ht'
  linarith [mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg M)]

theorem long_of_alive {a : ℝ} (ha : a * (d.period:ℝ) < 2*((d.drift:ℝ)-d.k)) :
    d.Alive ⊆ longForward d.k a := by
  intro w hw R
  obtain ⟨N,hN⟩ := exists_nat_gt ((a*(8*d.n) + 10*d.k) /
    (2*((d.drift:ℝ)-d.k) - a * (d.period:ℝ)))
  let M := max N R
  obtain ⟨x,y,hx,ht,hy,hs,hy',hp⟩ := late_endpoint hw M
  refine ⟨x,y,hx,ht,?_,?_,hy',hp⟩
  · have hk := d.hk
    have h₁ : (1:ℤ) ≤ d.period := by have := d.period_lower; omega
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg M)
    have h₃ : R ≤ M := le_max_right _ _
    omega
  have hu := (div_lt_iff₀ (sub_pos.mpr ha)).mp
    (hN.trans_le (Nat.cast_le.mpr (show N ≤ M from le_max_left _ _)))
  have he : (time y : ℝ) = d.period * (M:ℝ) + 8*d.n := by exact_mod_cast hy
  have hh : 2*((d.drift:ℝ)-d.k)*M-10*d.k ≤ 2*(y.1:ℝ)-time y := by exact_mod_cast hs
  rw [he] at hh ⊢
  linarith only [hu,hh]

end ProofAtlas.FPP.Lattice.Oriented.Mesh

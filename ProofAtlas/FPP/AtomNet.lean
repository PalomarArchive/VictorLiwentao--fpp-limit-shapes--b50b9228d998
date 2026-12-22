module

public import ProofAtlas.FPP.RestoreAtoms
public import ProofAtlas.FPP.RationalEval
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Computable Hausdorff approximations to the bounded samples in §8.2 -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice.Atoms

open Filter Topology Set Rounding
open scoped NNReal

variable {n d k : ℕ}

noncomputable def castPoint (x : ℚ × ℚ) : Plane := ((x.1 : ℝ),(x.2 : ℝ))

def sample (k : ℕ) (X : Fin d → ℚ × ℚ) (c : Counts n) : Fin d → ℚ :=
  fun i => k * rationalEval c (X i)

/-- Rational samples of the selected rows, with zero for degenerate laws. -/
def net (k : ℕ) (X : Fin d → ℚ × ℚ) (n : ℕ) : Finset (Fin d → ℚ) :=
  insert 0 ((atomRows k (n+1)).image (sample k X))

def netError (k n : ℕ) : ℚ := k * errorRat n

theorem netError_nonneg (k n : ℕ) : 0 ≤ (netError k n : ℝ) := by
  obtain ⟨π,p,h⟩ := width_attained n
  rw [netError, Rat.cast_mul, errorRat_eq, eta, Rat.cast_add, h]
  exact mul_nonneg (by positivity) (add_nonneg (by positivity) (gap_nonneg _ _ _))

theorem netError_tendsto (k : ℕ) : Tendsto (fun n => (netError k n : ℝ)) atTop (𝓝 0) := by
  simpa [netError] using errorRat_tendsto.const_mul (k:ℝ)

theorem zero_mem_net (k : ℕ) (X : Fin d → ℚ × ℚ) (n : ℕ) : 0 ∈ net k X n :=
  Finset.mem_insert_self ..

variable {X : Fin d → ℚ × ℚ}

private theorem sample_error (hX : ∀ i, ‖castPoint (X i)‖ = 1)
    (k : ℕ) {c : {c // c ∈ enumerate (n+1)}} {ρ : normalizedLaws}
    (hρ : Brackets (decode (Nat.succ_pos n) c) ρ (n+1)) :
    dist (fun i => (sample k X c.val i : ℝ))
      (fun i => (k:ℝ) * planeTime ρ (castPoint (X i))) ≤ netError k n := by
  refine (dist_pi_le_iff (netError_nonneg _ _)).mpr fun i => ?_
  have hx : max |(X i).1| |(X i).2| = 1 := by
    have h := hX i
    simp only [castPoint,Prod.norm_def,Real.norm_eq_abs] at h
    exact_mod_cast h
  rw [Real.dist_eq,sample,netError,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (rationalEval_error_bracket (Nat.succ_pos n) c hx hρ)
    (Nat.cast_nonneg k)

theorem net_covers (hk : 0 < k) (hX : ∀ i, ‖castPoint (X i)‖ = 1)
    (n : ℕ) (z : Fin d → ℝ) (hz : z ∈ boundedData k k (castPoint ∘ X)) :
    ∃ y ∈ net k X n, dist (fun i => (y i : ℝ)) z ≤ netError k n := by
  rw [boundedData_eq _ (by positivity : (0:ℝ≥0) < k)] at hz
  rcases hz with ⟨⟨u,π⟩,hu,rfl⟩ | hz
  · obtain ⟨c,hc,hπ⟩ := choose_atomRow (Nat.succ_pos n) (π := π) (y := u) hu
    refine ⟨sample k X c.val,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc),?_⟩
    simpa using sample_error hX k (c := c) hπ
  · rw [mem_singleton_iff] at hz
    refine ⟨0,zero_mem_net _ _ _,?_⟩
    simpa [hz,show (fun _ : Fin d => (0:ℝ)) = 0 from rfl] using netError_nonneg k n

theorem net_witness (hk : 0 < k) (hX : ∀ i, ‖castPoint (X i)‖ = 1)
    (n : ℕ) (y : Fin d → ℚ) (hy : y ∈ net k X n) :
    ∃ z ∈ boundedData k k (castPoint ∘ X), dist (fun i => (y i : ℝ)) z ≤ netError k n := by
  rw [boundedData_eq _ (by positivity : (0:ℝ≥0) < k)]
  rcases Finset.mem_insert.mp hy with rfl | hy
  · refine ⟨0, Or.inr rfl,?_⟩
    simpa [show (fun _ : Fin d => (0:ℝ)) = 0 from rfl] using netError_nonneg k n
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
  let C := (⟨c,(Finset.mem_filter.mp hc).1⟩ : {c // c ∈ enumerate (n+1)})
  obtain ⟨ρ,⟨u,hu⟩,hρ⟩ := restore_atomRow (Nat.succ_pos n) hk (c := C) hc
  refine ⟨_,Or.inl ⟨(u,ρ),hu,rfl⟩,?_⟩
  simpa [C] using sample_error hX k (c := C) hρ

theorem net_hausdorff (hk : 0 < k) (hX : ∀ i, ‖castPoint (X i)‖ = 1) (n : ℕ) :
    Metric.hausdorffDist ((fun y : Fin d → ℚ => fun i => (y i : ℝ)) '' ↑(net k X n))
      (boundedData k k (castPoint ∘ X)) ≤ netError k n := by
  refine Metric.hausdorffDist_le_of_mem_dist (netError_nonneg _ _) ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact net_witness hk hX n y hy
  · intro z hz
    obtain ⟨y,hy,h⟩ := net_covers hk hX n z hz
    exact ⟨_,⟨y,hy,rfl⟩,(dist_comm ..).trans_le h⟩

end ProofAtlas.FPP.Lattice.Atoms

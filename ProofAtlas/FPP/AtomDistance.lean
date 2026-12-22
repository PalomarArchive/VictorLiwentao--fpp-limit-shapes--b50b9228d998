module

public import ProofAtlas.FPP.AtomNet

/-! # Effective distance from a computable vector to the bounded sample set -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice.Atoms
open Metric Filter Topology

variable {k n d : ℕ} {X : Fin d → ℚ × ℚ}

def supDiff (u v : Fin d → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image fun i => |u i - v i|)).max' (Finset.insert_nonempty _ _)

noncomputable def castSamples (u : Fin d → ℚ) : Fin d → ℝ := fun i => u i

theorem cast_supDiff (u v : Fin d → ℚ) :
    (supDiff u v:ℝ) = dist (castSamples u) (castSamples v) := by
  apply le_antisymm
  · have hm := Finset.max'_mem _ (Finset.insert_nonempty (0:ℚ)
      (Finset.univ.image fun i => |u i - v i|))
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [supDiff,hm,Rat.cast_zero]
      exact dist_nonneg
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hm
    rw [supDiff,← he,Rat.cast_abs,Rat.cast_sub,← Real.dist_eq]
    exact dist_le_pi_dist (castSamples u) (castSamples v) i
  have hl : 0 ≤ supDiff u v := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  refine (dist_pi_le_iff (Rat.cast_nonneg.mpr hl)).mpr fun i => ?_
  rw [Real.dist_eq,castSamples,castSamples,← Rat.cast_sub,← Rat.cast_abs,Rat.cast_le]
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun i => |u i - v i|) (Finset.mem_univ i)))

def netDistance (k : ℕ) (X : Fin d → ℚ × ℚ) (n : ℕ) (u : Fin d → ℚ) : ℚ :=
  (net k X n).inf' ⟨0,zero_mem_net _ _ _⟩ (supDiff u)

theorem netDistance_error (hk : 0 < k) (hX : ∀ i, ‖castPoint (X i)‖ = 1)
    (n : ℕ) (u : Fin d → ℚ) :
    |(netDistance k X n u:ℝ) -
      infDist (castSamples u) (boundedData k k (castPoint ∘ X))| ≤ netError k n := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm]
    refine (le_infDist (s := boundedData k k (castPoint ∘ X)) ⟨0,Or.inr rfl⟩).mpr fun z hz => ?_
    obtain ⟨y,hy,he⟩ := net_covers hk hX n z hz
    have hlo : (netDistance k X n u:ℝ) ≤ dist (castSamples u) (castSamples y) := by
      rw [← cast_supDiff,Rat.cast_le]
      exact Finset.inf'_le _ hy
    rw [dist_comm] at he
    exact sub_le_iff_le_add.mpr (hlo.trans ((dist_triangle _ z _).trans (add_le_add_right he _)))
  · obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_eq_inf'
      (show (net k X n).Nonempty from ⟨0,zero_mem_net _ _ _⟩) (supDiff u)
    obtain ⟨z,hz,he⟩ := net_witness hk hX n y hy
    rw [netDistance,hy',cast_supDiff,sub_le_iff_le_add,add_comm]
    exact (infDist_le_dist_of_mem hz).trans
      ((dist_triangle _ (castSamples y) _).trans (add_le_add_right he _))

theorem precision_exists (k : ℕ) (ε : ℚ) (hε : 0 < ε) : ∃ n, netError k n < ε/2 := by
  obtain ⟨n,hn⟩ := ((netError_tendsto k).eventually
    (gt_mem_nhds (Rat.cast_pos.mpr (half_pos hε)))).exists
  exact ⟨n,Rat.cast_lt.mp hn⟩

/-- The input routine returns rational coordinates at a given positive tolerance. -/
def sampleDistance (k : ℕ) (X : Fin d → ℚ × ℚ) (approx : ℚ → Fin d → ℚ)
    (ε : ℚ) (hε : 0 < ε) : ℚ :=
  netDistance k X (Nat.find (precision_exists k ε hε)) (approx (ε/2))

theorem sampleDistance_spec (hk : 0 < k) (hX : ∀ i, ‖castPoint (X i)‖ = 1)
    {z : Fin d → ℝ} {approx : ℚ → Fin d → ℚ}
    (h : ∀ ε : ℚ, 0 < ε → dist (castSamples (approx ε)) z ≤ ε) (ε : ℚ) (hε : 0 < ε) :
    |(sampleDistance k X approx ε hε : ℝ) - infDist z (boundedData k k (castPoint ∘ X))| < ε := by
  let n := Nat.find (precision_exists k ε hε)
  let A := boundedData k k (castPoint ∘ X)
  let y := castSamples (approx (ε/2))
  have he : (netError k n : ℝ) < ((ε/2:ℚ):ℝ) :=
    Rat.cast_lt.mpr (Nat.find_spec (precision_exists k ε hε))
  have hd : |infDist y A - infDist z A| ≤ ((ε/2:ℚ):ℝ) := by
    rw [← Real.dist_eq]
    exact ((lipschitz_infDist_pt (s := A)).dist_le_mul y z).trans
      (by simpa using h _ (half_pos hε))
  refine lt_of_le_of_lt (abs_sub_le _ (infDist y A) _) ?_
  exact (add_lt_add_of_lt_of_le ((netDistance_error hk hX n _).trans_lt he)
    hd).trans_eq (by rw [← Rat.cast_add,add_halves])

end ProofAtlas.FPP.Lattice.Atoms

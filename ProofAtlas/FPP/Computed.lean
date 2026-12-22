module

public import ProofAtlas.FPP.Generator

/-!
# Exact evaluation on rational samples and terminating level search
-/

@[expose] public section

open Finset Filter Topology
namespace ProofAtlas.FPP.Lattice
open Rounding

/-- Evaluate (1.1) when the input provides rational reciprocal radii. -/
def testRat (k : ℕ) (g : Grid (k+1) → ℚ) : ℚ :=
  (family (k+1)).attach.inf' ((family_nonempty k).attach)
    fun F => F.val.sup' (vectors_nonempty F.property) fun z => ∑ p, z p * g p

private theorem cast_max {ι : Type} (s : Finset ι) (h : s.Nonempty) (f : ι → ℚ) :
    ((s.sup' h f : ℚ) : ℝ) = s.sup' h (fun i => (f i : ℝ)) := by
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' h f
    rw [he]
    exact le_sup' (fun i => (f i : ℝ)) hi
  · exact sup'_le _ _ fun _ hi => Rat.cast_le.mpr (le_sup' f hi)

private theorem cast_min {ι : Type} (s : Finset ι) (h : s.Nonempty) (f : ι → ℚ) :
    ((s.inf' h f : ℚ) : ℝ) = s.inf' h (fun i => (f i : ℝ)) := by
  apply le_antisymm
  · exact le_inf' _ _ fun _ hi => Rat.cast_le.mpr (inf'_le f hi)
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' h f
    rw [he]
    exact inf'_le (fun i => (f i : ℝ)) hi

theorem testRat_eq (K : Set Plane) (k : ℕ) (g : Grid (k+1) → ℚ)
    (hg : ∀ p, (g p : ℝ) = radial K (direction (Nat.succ_pos k) p)) :
    (testRat k g : ℝ) = test K k := by
  unfold testRat test
  rw [cast_min]
  refine inf'_congr _ rfl fun F _ => ?_
  rw [cast_max]
  refine sup'_congr _ rfl fun z _ => ?_
  simp [Rat.cast_sum, hg, radialSum, radial, div_eq_mul_inv]

def measurements (k : ℕ) : Finset (Counts (k+1) × Grid (k+1)) :=
  enumerate (k+1) ×ˢ univ

theorem measurements_nonempty (k : ℕ) : (measurements k).Nonempty :=
  (enumerate_nonempty k).product ⟨snap (k+1) eastDirection, mem_univ _⟩

/-- The error in (4.1), calculated entirely on finite types. -/
def errorRat (k : ℕ) : ℚ :=
  2*1458/((k+1 : ℕ) : ℚ) +
    (measurements k).sup' (measurements_nonempty k) fun p =>
      upperRat p.1 p.2 - LowerSearch.entry p.1 p.2

theorem errorRat_eq (k : ℕ) : errorRat k = eta k := by
  unfold errorRat eta width
  congr 1
  apply eq_of_forall_ge_iff
  intro B
  rw [sup'_le_iff, sup'_le_iff]
  constructor
  · rintro h ⟨π,p⟩ _
    obtain ⟨c, rfl⟩ := (rowEquiv (Nat.succ_pos k)).surjective π
    change (table k).hi (rowEquiv (Nat.succ_pos k) c) p -
      (table k).lo (rowEquiv (Nat.succ_pos k) c) p ≤ _
    rw [generated_hi, generated_lo]
    exact h (c.val,p) (mem_product.mpr ⟨c.property,mem_univ _⟩)
  · rintro h ⟨c,p⟩ hcp
    let r := (⟨c,(mem_product.mp hcp).1⟩ : {c // c ∈ enumerate (k+1)})
    have hr := h (rowEquiv (Nat.succ_pos k) r, p) (mem_univ _)
    change (table k).hi (rowEquiv (Nat.succ_pos k) r) p -
      (table k).lo (rowEquiv (Nat.succ_pos k) r) p ≤ _ at hr
    rw [generated_hi, generated_lo] at hr
    exact hr

theorem errorRat_tendsto : Tendsto (fun k => (errorRat k : ℝ)) atTop (𝓝 0) := by
  simp only [errorRat_eq]
  exact eta_tendsto

theorem exists_small_error (ε : ℚ) (hε : 0 < ε) : ∃ k, errorRat k < ε := by
  obtain ⟨k, hk⟩ := (errorRat_tendsto.eventually (gt_mem_nhds (Rat.cast_pos.mpr hε))).exists
  exact ⟨k, Rat.cast_lt.mp hk⟩

/-- Search successive levels. Returns the zero-based index of the first success. -/
def firstLevel (ε : ℚ) (hε : 0 < ε) : ℕ := Nat.find (exists_small_error ε hε)

theorem firstLevel_spec (ε : ℚ) (hε : 0 < ε) :
    errorRat (firstLevel ε hε) < ε := Nat.find_spec (exists_small_error ε hε)

theorem firstLevel_min (ε : ℚ) (hε : 0 < ε) (k : ℕ) (hk : k < firstLevel ε hε) :
    ε ≤ errorRat k := le_of_not_gt (Nat.find_min (exists_small_error ε hε) hk)

end ProofAtlas.FPP.Lattice

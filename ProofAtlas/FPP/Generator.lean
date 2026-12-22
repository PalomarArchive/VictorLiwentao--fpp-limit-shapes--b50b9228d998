module

public import ProofAtlas.FPP.Forms
public import ProofAtlas.FPP.LowerAlgorithm
public import ProofAtlas.FPP.UpperRat
public import ProofAtlas.FPP.Radial

/-!
# Finite rational-vector generator for the radial criterion

`family n` computes the set of sets in (1.1) from n alone. No law,
moment oracle, or target body is used. Its reciprocal-radius evaluation
is exactly the normalized test used in the proof of Theorem 1.1.
-/

@[expose] public section

open Finset Filter Topology
namespace ProofAtlas.FPP.Lattice
open Rounding

def vectors {n : ℕ} (c : Counts n) : Finset (Grid n → ℚ) :=
  forms n (LowerSearch.entry c) (upperRat c)

/-- The executable finite family at manuscript level n. -/
def family (n : ℕ) : Finset (Finset (Grid n → ℚ)) := (enumerate n).image vectors

theorem family_sparse {n : ℕ} {F : Finset (Grid n → ℚ)} (hF : F ∈ family n)
    {z : Grid n → ℚ} (hz : z ∈ F) : (univ.filter fun v => z v ≠ 0).card ≤ 2 := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hF
  exact forms_sparse hz

theorem vectors_nonempty {n : ℕ} {F : Finset (Grid n → ℚ)} (hF : F ∈ family n) :
    F.Nonempty := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hF
  exact forms_nonempty _ _ _

theorem enumerate_nonempty (k : ℕ) : (enumerate (k+1)).Nonempty := by
  obtain ⟨π⟩ := rows_nonempty k
  exact ⟨_, ((rowEquiv (Nat.succ_pos k)).symm π).property⟩

theorem family_nonempty (k : ℕ) : (family (k+1)).Nonempty :=
  (enumerate_nonempty k).image _

variable {k : ℕ}

theorem generated_lo (c : {c // c ∈ enumerate (k+1)}) :
    (table k).lo (rowEquiv (Nat.succ_pos k) c) = LowerSearch.entry c.val := by
  funext p
  apply Rat.cast_injective (α := ℝ)
  rw [table_lo, LowerSearch.entry_eq (Nat.succ_pos k)]
  rfl

theorem generated_hi (c : {c // c ∈ enumerate (k+1)}) :
    (table k).hi (rowEquiv (Nat.succ_pos k) c) = upperRat c.val := by
  funext p
  apply Rat.cast_injective (α := ℝ)
  rw [table_hi, upperRat_eq (Nat.succ_pos k)]
  rfl

noncomputable def radialSum (K : Set Plane) (k : ℕ) (z : Grid (k+1) → ℚ) : ℝ :=
  ∑ p, (z p : ℝ) / ProofAtlas.FPP.radius K (direction (Nat.succ_pos k) p)

/-- The literal finite minimum of maxima of the reciprocal-radius sums. -/
noncomputable def test (K : Set Plane) (k : ℕ) : ℝ :=
  (family (k+1)).attach.inf' ((family_nonempty k).attach)
    fun F => F.val.sup' (vectors_nonempty F.property) (radialSum K k)

theorem generated_value (K : Set Plane) (c : {c // c ∈ enumerate (k+1)}) :
    rowValue (↑(k+1 : ℕ)) ((table k).lo (rowEquiv (Nat.succ_pos k) c))
      ((table k).hi (rowEquiv (Nat.succ_pos k) c)) (radial K ∘ (table k).point) =
    (vectors c.val).sup' (forms_nonempty _ _ _) (radialSum K k) := by
  rw [generated_lo, generated_hi, rowValue_eq_max]
  apply sup'_congr _ rfl
  intro z _
  exact sum_congr rfl fun p _ => by
    change (z p : ℝ) * (1 / ProofAtlas.FPP.radius K _) = (z p : ℝ) / _
    rw [one_div, div_eq_mul_inv]

theorem test_eq_phi (K : Set Plane) (k : ℕ) : test K k = phi K k := by
  unfold test phi Test.value
  apply eq_of_forall_ge_iff
  intro b
  rw [inf'_le_iff, inf'_le_iff]
  constructor
  · rintro ⟨⟨F, hF⟩, _, h⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hF
    refine ⟨rowEquiv (Nat.succ_pos k) ⟨c,hc⟩, mem_univ _, ?_⟩
    rw [generated_value]
    exact h
  · rintro ⟨π, _, h⟩
    obtain ⟨c, rfl⟩ := (rowEquiv (Nat.succ_pos k)).surjective π
    rw [generated_value] at h
    exact ⟨⟨vectors c.val, mem_image_of_mem _ c.property⟩, mem_attach _ _, h⟩

theorem generated_criterion {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν : AdmissibleLaw, limitShape ν = K) ↔
      0 ∈ interior K ∧ BddAbove (Set.range (test K)) := by
  rw [show test K = phi K from funext (test_eq_phi K)]
  exact radial_criterion hk hc

theorem generated_attainment {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (ho : 0 ∈ interior K) (hb : BddAbove (Set.range (test K))) :
    IsLeast (realizingMoments K) (sSup (Set.range (test K))) ∧
      Tendsto (test K) atTop (𝓝 (sSup (Set.range (test K)))) := by
  rw [show test K = phi K from funext (test_eq_phi K)] at hb ⊢
  exact radial_attainment hk hc ho hb

theorem generated_divergence {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (ho : 0 ∈ interior K) (h : ¬∃ ν : AdmissibleLaw, limitShape ν = K) :
    Tendsto (test K) atTop atTop := by
  rw [show test K = phi K from funext (test_eq_phi K)]
  exact radial_divergence hk hc ho h

end ProofAtlas.FPP.Lattice

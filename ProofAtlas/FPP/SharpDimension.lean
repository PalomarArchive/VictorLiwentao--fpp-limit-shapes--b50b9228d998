module

public import ProofAtlas.FPP.OpenBox
public import ProofAtlas.FPP.SlotOrder

/-!
# Sharp Hausdorff dimension and simultaneous prescription of radial data
The first two assertions of Theorem 1.2 in the original order of the samples.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory
open scoped NNReal ENNReal

variable {d k : ℕ} {S : Fin d → ℝ}

/-- Both families realize the entire same closed box, including its faces. -/
theorem radial_box (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) {ε : ℝ≥0} (hε : 0 < ε) : RadialBox k S ε := by
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨T,hT,e,he⟩ := Layers.complete_slots (j:=j) hs hi (by omega)
    exact (Layers.open_box hT hε).project e he

/-- The sharp dimension formula of Theorem 1.2 for every list of distinct
directions in the unit sector. -/
theorem dimH_radialData (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) :
    dimH (radialData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) := by
  let m := min d (2*k-1)
  let e : Fin m ↪ Fin d := Fin.castLEEmb (min_le_left _ _)
  have h := radial_box hk (fun i => hs (e i)) (hi.comp e.injective)
    (min_le_right d (2*k-1)) (ε:=1) zero_lt_one
  refine le_antisymm (dimH_radialData_le _ _) ?_
  refine le_trans ?_ (radialData_project_dimH_le k S e)
  change _ ≤ dimH (radialData k (fun i => S (e i)))
  rw [h.dimH]
  rcases le_total d (2*k-1) with hle|hle
  · simpa only [m,min_eq_left hle] using (min_le_left (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞))
  · simpa only [m,min_eq_right hle] using (min_le_right (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞))

end ProofAtlas.FPP.Lattice

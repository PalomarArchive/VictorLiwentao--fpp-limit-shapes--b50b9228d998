module

public import ProofAtlas.FPP.Oriented

/-! # Speeds in the half-line process -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProofAtlas.FPP.Lattice.Oriented

/-- In probability, the rightmost endpoint from the left half-line
has signed displacement b n + o(n). The zero truncation is on the
first Cartesian coordinate before converting to signed displacement. -/
def RightLimit (p : ℝ≥0) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n : ℕ in atTop,
    field (twoPoint p).val {w | ε * n ≤ |rightScore n 0 w - b*n|} < δ

end ProofAtlas.FPP.Lattice.Oriented

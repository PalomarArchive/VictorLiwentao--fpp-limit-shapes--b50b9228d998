module

public import ProofAtlas.FPP.LocalSum
public import ProofAtlas.FPP.Rational

/-!
# Executable strict lower certificates

All assignments, candidate endpoints and paths are enumerated on finite
types. The comparison of cost and displacement is non-strict, while
the comparison of the resulting probability with β is strict.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.LowerSearch
open Rounding

variable {n : ℕ}

def vertices (H ℓ : ℕ) : Finset Vertex :=
  let s := Ico (-(H : ℤ) * ℓ) ((ℓ : ℤ) + (H : ℤ) * ℓ)
  s ×ˢ s

theorem vertices_eq (H ℓ : ℕ) : (vertices H ℓ : Set Vertex) = enlarged H ℓ 0 := by
  ext x
  simp [vertices, enlarged, window]

def allowance (q : ℚ × ℚ) (d : Vertex) (j H ℓ : ℕ) : ℚ :=
  q.1 * d.1 + q.2 * d.2 + 1/(j : ℚ) * (H*ℓ : ℕ)

theorem allowance_eq (q : ℚ × ℚ) (d : Vertex) (j H ℓ : ℕ) :
    (allowance q d j H ℓ : ℝ) =
      functional q (point d) + 1/(j : ℝ) * (H*ℓ : ℕ) := by
  simp [allowance, functional_apply, point]

def bad (q : ℚ × ℚ) (j H ℓ : ℕ) (w : Bond → ℚ) : Bool :=
  decide (∃ x ∈ vertices 0 ℓ, ∃ y ∈ vertices H ℓ, radius (y-x) = H*ℓ ∧
    ∃ l ∈ paths (vertices H ℓ) x y, (l.map w).sum ≤ allowance q (y-x) j H ℓ)

theorem bad_iff (q : ℚ × ℚ) (j H ℓ : ℕ) (S : Finset Bond) (s : S → Index n) :
    bad q j H ℓ (weigh S s) = true ↔
      weighReal S s ∈ crossing H ℓ (functional q) (1/(j : ℝ)) := by
  unfold bad crossing
  rw [← vertices_eq, ← vertices_eq]
  simp only [decide_eq_true_eq, Set.mem_iUnion₂, Set.mem_ofPred_eq, Finset.mem_coe, paths_cheap,
    exists_prop, and_assoc]
  have h (l : List Bond) (d : Vertex) : (l.map (weigh S s)).sum ≤ allowance q d j H ℓ ↔
      ((l.map (weighReal S s)).sum : ℝ) ≤
        functional q (point d) + 1/(j : ℝ) * (H*ℓ : ℕ) := by
    rw [← allowance_eq, ← sum_weigh, Rat.cast_le]
  simp only [h]

def fastProbability (c : Counts n) (q : ℚ × ℚ) (j H ℓ : ℕ) : ℚ :=
  let S := allPairs (vertices H ℓ)
  localSum c S fun s => if bad q j H ℓ (weigh S s) then 1 else 0

theorem fastProbability_eq (hn : 0 < n) (c : {c // c ∈ enumerate n})
    (q : ℚ × ℚ) (j H ℓ : ℕ) :
    (fastProbability c.val q j H ℓ : ℝ) =
      (field (decode hn c).val (crossing H ℓ (functional q) (1/(j : ℝ)))).toReal := by
  classical
  unfold fastProbability
  apply localSum_event hn c
  · rw [allPairs_coe, vertices_eq]
    refine ⟨(crossing_closed _ _ _ _).measurableSet, ?_⟩
    intro w w' he
    simp only [crossing, Set.mem_iUnion₂]
    rintro ⟨x, hx, y, hy, l, hp, hb⟩
    refine ⟨x, hx, y, hy, l, hp, ?_⟩
    rw [← List.map_congr_left (fun e h => he (hp.edges e h))]
    exact hb
  · intro s
    exact if_congr (bad_iff _ _ _ _ _ _) rfl rfl

def size (q : ℚ × ℚ) := |q.1| + |q.2|

theorem size_eq (q : ℚ × ℚ) : (size q : ℝ) = coeffNorm q := by simp [size, coeffNorm]

def power (a : ℚ) (H j : ℕ) : ℕ :=
  let δ := 1 / (j : ℚ)
  ⌈2 * (a + δ) * ((2*H+3 : ℕ)^2 : ℕ) / δ⌉₊

theorem power_eq (a : ℚ) (H j : ℕ) : power a H j = exponent H a (1 / (j : ℝ)) := by
  apply eq_of_forall_ge_iff
  intro m
  simp only [power, exponent, card_colors, Nat.ceil_le]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

def beta (q : ℚ × ℚ) (H j : ℕ) : ℚ :=
  ((4 * (((2*H+3)^2 : ℕ) : ℚ))⁻¹)^power (size q) H j

theorem beta_eq (q : ℚ × ℚ) (H j : ℕ) : (beta q H j : ℝ) =
    (threshold H (coeffNorm q) (1 / (j : ℝ))).toReal := by
  rw [← threshold_rational, card_colors, beta, power_eq, size_eq]

theorem accept_iff (hn : 0 < n) (c : {c // c ∈ enumerate n})
    (q : ℚ × ℚ) (j H ℓ : ℕ) :
    fastProbability c.val q j H ℓ < beta q H j ↔
      field (decode hn c).val (crossing H ℓ (functional q) (1/(j : ℝ))) <
        threshold H (coeffNorm q) (1/(j : ℝ)) := by
  have hd : 0 < (Fintype.card (Colors H) : ℝ≥0∞) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Rat.cast_lt (K := ℝ), fastProbability_eq hn, beta_eq]
  exact ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.pow_ne_top
      (ENNReal.inv_lt_top.mpr (by positivity)).ne)

end ProofAtlas.FPP.Lattice.LowerSearch

module

public import ProofAtlas.FPP.Radial
public import ProofAtlas.FPP.Enumeration
public import Mathlib.Data.List.Lex

/-!
# The deterministic row and scale selection in §5.1
Use the list of actual probabilities in increasing order of the atoms.
For the first minimizing list the set of optimal nonnegative scales is
closed and bounded. Its minimum supplies a unique tie rule at each level.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Selection

variable {k : ℕ}

def probabilities (r : TableRow k) : List ℝ≥0 :=
  List.ofFn fun i : Rounding.Index (k+1) => r.val.val {Rounding.atom i}

theorem probabilities_injective (k : ℕ) : Function.Injective (probabilities (k:=k)) := by
  intro r s he
  have hc : Rounding.rowCounts r.val (k+1) = Rounding.rowCounts s.val (k+1) := by
    funext i
    apply Fin.ext
    exact congrArg (Rounding.count (k+1)) (congrFun (List.ofFn_injective he) i)
  apply Subtype.ext
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [← Rounding.atomic_rowCounts (Nat.succ_pos k) r.property,
      ← Rounding.atomic_rowCounts (Nat.succ_pos k) s.property,hc]

def score (K : Set Plane) (r : TableRow k) :=
  rowValue (↑(k+1:ℕ)) ((table k).lo r) ((table k).hi r) (radial K ∘ (table k).point)

theorem min_row (K : Set Plane) (k : ℕ) :
    ∃ r : TableRow k, score K r = phi K k ∧
      ∀ s : TableRow k, score K s = phi K k → probabilities r ≤ probabilities s := by
  classical
  let : Nonempty (TableRow k) := rows_nonempty k
  let M := Finset.univ.filter (fun r : TableRow k => score K r = phi K k)
  have hM : M.Nonempty := by
    obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty (α:=TableRow k)) (score K)
    exact ⟨r,Finset.mem_filter.mpr ⟨hr,he.symm⟩⟩
  obtain ⟨r,hr,h⟩ := Finset.exists_min_image M probabilities hM
  exact ⟨r,(Finset.mem_filter.mp hr).2,fun s hs => h s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩

def row (K : Set Plane) (k : ℕ) : TableRow k := (min_row K k).choose

theorem score_row (K : Set Plane) (k : ℕ) : score K (row K k) = phi K k :=
  (min_row K k).choose_spec.1

theorem lex_first (K : Set Plane) (s : TableRow k) (hs : score K s = phi K k) :
    probabilities (row K k) ≤ probabilities s := (min_row K k).choose_spec.2 s hs

theorem lex_unique (K : Set Plane) (s : TableRow k) (hs : score K s = phi K k)
    (hle : ∀ t : TableRow k, score K t = phi K k → probabilities s ≤ probabilities t) :
    s = row K k :=
  probabilities_injective k ((hle _ (score_row K k)).antisymm (lex_first K s hs))

private theorem level_pos (k : ℕ) : 0 < (↑(k+1:ℕ):ℚ) := by positivity

local instance (k : ℕ) : Nonempty (Grid (k+1)) := ⟨snap _ eastDirection⟩

def errors (K : Set Plane) (k : ℕ) (c : ℝ) (i : Grid (k+1)) :=
  intervalError (c * (table k).lo (row K k) i) (c * (table k).hi (row K k) i)
    (radial K ((table k).point i))

def optimal (K : Set Plane) (k : ℕ) : Set ℝ :=
  Icc 0 (phi K k) ∩ {c | ∀ i, errors K k c i ≤ (phi K k-c)/(↑(k+1:ℕ):ℝ)}

theorem optimal_nonempty (K : Set Plane) (k : ℕ) : (optimal K k).Nonempty := by
  obtain ⟨c,hc,hc',h⟩ := (rowValue_le_iff (level_pos k) _ _ _ _).mp (score_row K k).le
  refine ⟨c,⟨hc,hc'⟩,fun i => ?_⟩
  simpa only [errors,Function.comp_apply,Rat.cast_natCast] using h i

theorem optimal_compact (K : Set Plane) (k : ℕ) : IsCompact (optimal K k) := by
  apply isCompact_Icc.inter_right
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le (by unfold errors intervalError; fun_prop) (by fun_prop)

def primal (K : Set Plane) (k : ℕ) :=
  scaleCost (↑(k+1:ℕ)) ((table k).lo (row K k)) ((table k).hi (row K k))
    (radial K ∘ (table k).point)

theorem optimal_eq (K : Set Plane) (k : ℕ) :
    optimal K k = {c | 0 ≤ c ∧ primal K k c = phi K k} := by
  ext c
  have he : primal K k c =
      c + (↑(k+1:ℕ):ℝ) * Finset.univ.sup' Finset.univ_nonempty (errors K k c) := by
    simp only [primal,scaleCost,Rat.cast_natCast]
    rfl
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.succ_pos k)
  have hle : primal K k c ≤ phi K k ↔
      ∀ i, errors K k c i ≤ (phi K k-c)/(↑(k+1:ℕ):ℝ) := by
    rw [he,add_comm,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ hp,Finset.sup'_le_iff]
    simp
  constructor
  · intro h
    refine ⟨h.1.1,(hle.mpr h.2).antisymm ?_⟩
    rw [← score_row K k]
    exact (rowValue_isLeast (level_pos k) _ _ _).2 ⟨c,h.1.1,rfl⟩
  rintro ⟨hc,heq⟩
  have hb := hle.mp heq.le
  refine ⟨⟨hc,?_⟩,hb⟩
  have ht : 0 ≤ (phi K k-c)/(↑(k+1:ℕ):ℝ) :=
    (le_max_left _ _).trans (hb (snap _ eastDirection))
  rw [le_div_iff₀ hp,zero_mul] at ht
  exact sub_nonneg.mp ht

def factor (K : Set Plane) (k : ℕ) : ℝ := sInf (optimal K k)

theorem factor_mem (K : Set Plane) (k : ℕ) : factor K k ∈ optimal K k :=
  (optimal_compact K k).sInf_mem (optimal_nonempty K k)

theorem factor_least (K : Set Plane) (k : ℕ) :
    IsLeast {c | 0 ≤ c ∧ primal K k c = phi K k} (factor K k) := by
  rw [← optimal_eq]
  exact ⟨factor_mem K k,fun _ hc => csInf_le (optimal_compact K k).bddBelow hc⟩

theorem factor_bounds (K : Set Plane) (k : ℕ) : factor K k ∈ Icc (0:ℝ) (phi K k) :=
  (factor_mem K k).1

theorem approach (K : Set Plane) (k : ℕ) (i : Grid (k+1)) :
    |radial K ((table k).point i) - factor K k * profile (row K k).val ((table k).point i)| ≤
      (phi K k - factor K k) / (↑(k+1:ℕ):ℝ) + factor K k * eta k := by
  have hh := (factor_mem K k).2 i
  obtain ⟨hu,hl⟩ := max_le_iff.mp (max_le_iff.mp hh).2
  have hr : (table k).Contains (row K k) (profile (row K k).val) := by
    intro p
    rw [table_lo,table_hi]
    exact ⟨lower_le_planeTime _ _ _,planeTime_le_upper _ _ _⟩
  have hn := (factor_bounds K k).1
  have hw := mul_le_mul_of_nonneg_left (table_covers.width k (row K k) i) hn
  have h₁ := mul_le_mul_of_nonneg_left (hr i).1 hn
  have h₂ := mul_le_mul_of_nonneg_left (hr i).2 hn
  apply abs_le.mpr
  constructor <;> linarith only [hu,hl,hw,h₁,h₂]

end Selection

def selectedLaw (K : Set Plane) (k : ℕ) : ProbabilityMeasure ℝ≥0 :=
  scale (Selection.row K k).val.val (Selection.factor K k).toNNReal

end ProofAtlas.FPP.Lattice

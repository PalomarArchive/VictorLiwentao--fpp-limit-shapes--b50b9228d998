module

public import ProofAtlas.FPP.FaceValues
public import ProofAtlas.FPP.SlotOrder
public import Mathlib.Data.List.Lex

/-!
# Executable finite search for interpolation boxes (§6.4)

Enumerate signed integer input corners on a common mesh. Also enumerate
rational completions of the sample list and maps back to the requested
coordinates, so the algorithm never has to evaluate the contact threshold.
Each successful test outputs rational interval endpoints.
-/

@[expose] public section
namespace ProofAtlas.FPP.Lattice.BoxSearch

open Set Function MeasureTheory Layers Layers.Mesh
open scoped NNReal ENNReal

variable {d j n : ℕ}

abbrev Output (d : ℕ) := Fin d → ℚ × ℚ

abbrev Candidate (j d : ℕ) := (QData j × (Fin d → Slot j)) × Code j × Code j

def codes (j n : ℕ) : Finset (Code j) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) n

def lists (j n : ℕ) : Finset (QData j) :=
  Fintype.piFinset fun _ => LowerSearch.coordinates n

def candidates (j d n : ℕ) : Finset (Candidate j d) :=
  (lists j n ×ˢ Finset.univ) ×ˢ codes j n ×ˢ codes j n

def check (S : Fin d → ℚ) (ε : ℚ) (n : ℕ) (x : Candidate j d) : Bool :=
  decide (∀ i, x.1.1 (x.1.2 i) = S i) && pass n x.1.1 x.2.1 x.2.2 ε

def endpoints (n : ℕ) (x : Candidate j d) : Output d := fun i =>
  (lowerEnd n x.1.1 x.2.1 x.2.2 (x.1.2 i), upperEnd n x.1.1 x.2.1 x.2.2 (x.1.2 i))

def stage (j : ℕ) (S : Fin d → ℚ) (ε : ℚ) (n : ℕ) : Finset (Output d) :=
  ((candidates j d n).filter fun x => check S ε n x).image (endpoints n)

def key (v : Output d) : List (ℚ ×ₗ ℚ) := List.ofFn fun i => toLex (v i)

theorem key_injective : Injective (key (d:=d)) :=
  fun _ _ he => funext fun i => toLex.injective (congrFun (List.ofFn_injective he) i)

def first (V : Finset (Output d)) (hV : V.Nonempty) : Output d :=
  letI : LinearOrder (Output d) := LinearOrder.lift' key key_injective
  V.min' hV

theorem first_mem (V : Finset (Output d)) (hV : V.Nonempty) : first V hV ∈ V := by
  let : LinearOrder (Output d) := LinearOrder.lift' key key_injective
  exact V.min'_mem hV

/-- The requested specification, in the original sample order. Endpoints
are included for both the finite law and the smooth-density law. -/
def Realized (k : ℕ) (S : Fin d → ℚ) (ε : ℚ) (V : Output d) : Prop :=
  (∀ i, (V i).1 < (V i).2) ∧ ∀ y : Fin d → ℝ,
    (∀ i, y i ∈ Icc ((V i).1:ℝ) ((V i).2:ℝ)) →
      (∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧
        (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+(ε:ℝ).toNNReal)) ∧
        ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i) ∧
      (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+(ε:ℝ).toNNReal) ∧
        ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i)

theorem stage_sound {S : Fin d → ℚ} (hi : Injective S) {ε : ℚ} (hε : 0 < ε)
    {v : Output d} (hv : v ∈ stage j S ε n) : Realized (j+1) S ε v := by
  classical
  obtain ⟨⟨⟨T,e⟩,a,b⟩,h,rfl⟩ := Finset.mem_image.mp hv
  have hh := (Finset.mem_filter.mp h).2
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨he,ht⟩ := hh
  have hei : Injective e := by
    intro i r hir
    apply hi
    rw [← he i,← he r,hir]
  obtain ⟨hab,hm⟩ := pass_sound hε ht
  refine ⟨fun i => Rat.cast_lt.mp (hab (e i)),fun y hy => ?_⟩
  let A := realData (lowerEnd n T a b)
  let B := realData (upperEnd n T a b)
  let z := Function.extend e y A
  have hz (i) : z (e i) = y i := hei.extend_apply y A i
  have hZ (r) : A r ≤ z r ∧ z r ≤ B r := by
    by_cases hr : ∃ i, e i = r
    · obtain ⟨i,rfl⟩ := hr
      rw [hz]
      exact hy i
    rw [show z r = _ from Function.extend_apply' y A r hr]
    exact ⟨le_rfl,(hab r).le⟩
  obtain ⟨⟨ν,hf,hb,hν⟩,μ,hμ,hμ'⟩ := hm z ⟨fun i => (hZ i).1,fun i => (hZ i).2⟩
  refine ⟨⟨ν,hf,hb,fun i => ?_⟩,μ,hμ,fun i => ?_⟩
  · rw [gauge_limitShape,← he i,hν,hz]
  · rw [gauge_limitShape,← he i,hμ',hz]

theorem complete {S : Fin d → ℚ} (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Injective S)
    (hd : d ≤ 2*j+1) :
    ∃ T : QData j, Ordered (realData T) ∧ ∃ e : Fin d → Slot j, ∀ i, T (e i) = S i := by
  classical
  have hsub : range S ⊆ Icc (0:ℚ) 1 := range_subset_iff.mpr hs
  have hc : (range S).ncard ≤ 2*j+1 := by simpa [ncard_range_of_injective hi] using hd
  obtain ⟨U,hu,hU,hc⟩ := (Icc_infinite zero_lt_one).exists_superset_ncard_eq hsub
    (finite_range _) hc
  have hf := finite_of_ncard_pos (show 0 < U.ncard by omega)
  let s := hf.toFinset
  have he : (s : Set ℚ) = U := hf.coe_toFinset
  have hs' : s.card = 2*j+1 := by rw [← ncard_coe_finset,he,hc]
  let f := s.orderEmbOfFin hs'
  have hr : range f = U := (Finset.range_orderEmbOfFin s hs').trans he
  have hm (i) : (f i:ℝ) ∈ Icc (0:ℝ) 1 := by
    have h := hU (hr ▸ mem_range_self i)
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hex (i) : ∃ a : Slot j, f (slotIndex a) = S i := by
    have h : S i ∈ range f := hr.symm ▸ hu (mem_range_self i)
    obtain ⟨r,hr⟩ := h
    obtain ⟨a,ha⟩ := (slotIndex_bijective j).2 r
    exact ⟨a, by rw [ha,hr]⟩
  choose e he using hex
  exact ⟨f ∘ slotIndex,ordered_of_sorted hm
    (fun _ _ h => Rat.cast_lt.mpr (f.strictMono h)),e,he⟩

end ProofAtlas.FPP.Lattice.BoxSearch

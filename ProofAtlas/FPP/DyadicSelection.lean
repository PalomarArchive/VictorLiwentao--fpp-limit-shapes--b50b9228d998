module

public import ProofAtlas.FPP.CompactifiedMoments

/-!
# First infinitely occupied dyadic boxes

Within the previously retained indices take the lexicographically first
dyadic box containing infinitely many terms. Choose the first retained
index larger than the last one. The compactified moments are Cauchy on
this particular subsequence.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Selection
open Filter Topology Set MeasureTheory
open scoped NNReal

/-- All intervals are left-closed and right-open except for the final one. -/
def digit (j : ℕ) (x : ℝ) : Fin (2^j) :=
  ⟨min ⌊x*2^j⌋₊ (2^j-1),lt_of_le_of_lt (min_le_right _ _) (by
    have : 0 < (2:ℕ)^j := by positivity
    omega)⟩

theorem digit_bounds (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((digit j x).val:ℝ) ≤ x*2^j ∧ x*2^j ≤ (digit j x).val + (1:ℝ) := by
  have hp : 0 < (2:ℕ)^j := by positivity
  have hx₀ := hx.1
  unfold digit
  constructor
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  simp only [Nat.cast_min, ← min_add_add_right]
  refine le_min (Nat.lt_floor_add_one _).le ?_
  rw [Nat.cast_sub hp,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
  exact mul_le_of_le_one_left (by positivity) hx.2

theorem same_digit (j : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (he : digit j x = digit j y) : dist x y ≤ (2:ℝ)⁻¹ ^ j := by
  have h := digit_bounds j hx
  rw [he] at h
  rw [Real.dist_eq,inv_pow,← one_div,le_div_iff₀ (by positivity),← abs_of_pos
    (show 0 < (2:ℝ)^j by positivity),← abs_mul,abs_le,sub_mul]
  constructor <;> linarith [(digit_bounds j hy).1,(digit_bounds j hy).2]

abbrev Box (j : ℕ) := Lex (Fin j → Fin (2^j))
abbrev Pool := {A : Set ℕ // A.Infinite}

variable (μ : ℕ → ProbabilityMeasure ℝ≥0)

def box (j n : ℕ) : Box j := toLex fun i => digit j (moment (μ n) i)

def inside (j : ℕ) (A : Pool) (B : Box j) : Set ℕ :=
  {n | n ∈ A.val ∧ box μ j n = B}

def occupied (j : ℕ) (A : Pool) : Finset (Box j) := by
  classical
  exact Finset.univ.filter fun B => (inside μ j A B).Infinite

theorem mem_occupied (j : ℕ) (A : Pool) (B : Box j) :
    B ∈ occupied μ j A ↔ (inside μ j A B).Infinite := by
  classical
  simp [occupied]

theorem occupied_nonempty (j : ℕ) (A : Pool) : (occupied μ j A).Nonempty := by
  let : Infinite A.val := A.property.to_subtype
  obtain ⟨B,hB⟩ := Finite.exists_infinite_fiber (fun n : A.val => box μ j n.val)
  refine ⟨B,(mem_occupied μ j A B).mpr ?_⟩
  refine ((infinite_coe_iff.mp hB).image (f:=Subtype.val) Subtype.val_injective.injOn).mono ?_
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n.property,hn⟩

def firstBox (j : ℕ) (A : Pool) : Box j :=
  (occupied μ j A).min' (occupied_nonempty μ j A)

theorem firstBox_le (j : ℕ) (A : Pool) (B : Box j) (h : (inside μ j A B).Infinite) :
    firstBox μ j A ≤ B :=
  Finset.min'_le _ _ ((mem_occupied _ _ _ _).mpr h)

def retain (j : ℕ) (A : Pool) : Pool :=
  ⟨inside μ j A (firstBox μ j A),
    (mem_occupied μ j A _).mp ((occupied μ j A).min'_mem (occupied_nonempty μ j A))⟩

def pool : ℕ → Pool
  | 0 => ⟨univ,infinite_univ⟩
  | j+1 => retain μ (j+1) (pool j)

theorem pool_anti : Antitone (fun j => (pool μ j).val) :=
  antitone_nat_of_succ_le fun j => by
    rw [pool]
    exact fun _ hn => hn.1

def next (j k : ℕ) : ℕ := sInf ((pool μ j).val ∩ Ici k)

theorem next_spec (j k : ℕ) :
    IsLeast ((pool μ j).val ∩ Ici k) (next μ j k) := by
  obtain ⟨n,hn,hk⟩ := (pool μ j).property.exists_gt k
  exact ⟨Nat.sInf_mem ⟨n,hn,hk.le⟩,fun _ h => Nat.sInf_le h⟩

/-- Since the rows start at index 0, the first box is at stage 1. -/
def index : ℕ → ℕ
  | 0 => next μ 1 0
  | j+1 => next μ (j+2) (index j + 1)

theorem index_strict : StrictMono (index μ) :=
  strictMono_nat_of_lt_succ fun j => by rw [index]; exact (next_spec μ _ _).1.2

theorem index_mem (n : ℕ) : index μ n ∈ (pool μ (n+1)).val := by
  cases n <;> rw [index] <;> exact (next_spec μ _ _).1.1

theorem box_index {j n : ℕ} (hn : j ≤ n) :
    box μ (j+1) (index μ n) = firstBox μ (j+1) (pool μ j) := by
  have h : index μ n ∈ (pool μ (j+1)).val :=
    pool_anti μ (Nat.succ_le_succ hn) (index_mem μ n)
  rw [pool] at h
  exact h.2

theorem index_digit {j n i : ℕ} (hn : j ≤ n) (hi : i ≤ j) :
    digit (j+1) (moment (μ (index μ n)) i) = ofLex (firstBox μ (j+1) (pool μ j)) ⟨i,Nat.lt_succ_of_le hi⟩ :=
  congrFun (congrArg ofLex (box_index μ hn)) ⟨i,Nat.lt_succ_of_le hi⟩

theorem moment_cauchy (i : ℕ) :
    CauchySeq (fun n => moment (μ (index μ n)) i) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2:ℝ)⁻¹ < 1)
  let j := max i k
  refine ⟨j,fun m hm n hn => ?_⟩
  have hi : i ≤ j := le_max_left _ _
  have hkj : k ≤ j+1 := (le_max_right _ _).trans (Nat.le_succ _)
  have hh := same_digit (j+1) (moment_mem (μ (index μ m)) i) (moment_mem (μ (index μ n)) i)
    ((index_digit μ hm hi).trans (index_digit μ hn hi).symm)
  exact hh.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hkj).trans_lt hk)

theorem unique_subseq {ν ρ : ProbabilityMeasure ℝ≥0} {φ ψ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (hν : Tendsto (μ ∘ index μ ∘ φ) atTop (𝓝 ν))
    (hρ : Tendsto (μ ∘ index μ ∘ ψ) atTop (𝓝 ρ)) : ν = ρ := by
  apply moment_injective
  funext i
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (moment_cauchy μ i)
  exact (tendsto_nhds_unique (((moment_continuous i).tendsto _).comp hν) (hx.comp hφ)).trans
    (tendsto_nhds_unique (hx.comp hψ) (((moment_continuous i).tendsto _).comp hρ))

end ProofAtlas.FPP.Lattice.Selection

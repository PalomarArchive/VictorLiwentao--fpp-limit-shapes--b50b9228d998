module

public import ProofAtlas.FPP.DyadicSelection
public import ProofAtlas.FPP.SelectLimit
public import ProofAtlas.FPP.LawNorm

/-! # Recovery of an optimal law by the dyadic selection of §5.1 -/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Selection

variable (μ : ℕ → ProbabilityMeasure ℝ≥0)

/-- Any weak limit along a sub-subsequence of the dyadic indices is
already the weak limit along all of them, for a relatively compact family. -/
theorem tendsto_index {ν : ProbabilityMeasure ℝ≥0} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (μ ∘ index μ ∘ φ) atTop (𝓝 ν))
    (hc : ∀ f : ℕ → ℕ, StrictMono f → ∃ ρ : ProbabilityMeasure ℝ≥0,
      ∃ g : ℕ → ℕ, StrictMono g ∧ Tendsto (μ ∘ f ∘ g) atTop (𝓝 ρ)) :
    Tendsto (μ ∘ index μ) atTop (𝓝 ν) := by
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨b,hb,hab⟩ := strictMono_subseq_of_tendsto_atTop ha
  obtain ⟨ρ,g,hg,hρ⟩ := hc _ ((index_strict μ).comp hab)
  have he := unique_subseq μ hφ.tendsto_atTop (hab.comp hg).tendsto_atTop hν hρ
  exact ⟨b ∘ g,he.symm ▸ hρ⟩

end Selection

open Selection

variable {K : Set Plane}

/-- Every weak cluster point of the original scaled rows is an admissible
law realizing the body with the least possible four-sample moment scale. -/
theorem selectedLaw_cluster (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) {μ : ProbabilityMeasure ℝ≥0}
    (hμ : MapClusterPt μ atTop (selectedLaw K)) :
    ∃ ν : AdmissibleLaw, ν.val = μ ∧ limitShape ν = K ∧
      (momentScale ν.val:ℝ) = sInf (realizingMoments K) := by
  obtain ⟨φ,hφ,h⟩ := hμ.tendsto_subseq
  obtain ⟨ν,hν,hm,ψ,hψ,ht⟩ := selectedLaw_optimal hk hc ho hb φ hφ
  exact ⟨ν,tendsto_nhds_unique ht (h.comp hψ.tendsto_atTop),hν,hm⟩

/-- Fully specified sequence of indices. The first infinite-occurrence
predicate in each successive box search is a noncomputable operation. -/
def recoveryIndex (K : Set Plane) : ℕ → ℕ := index (selectedLaw K)

theorem recoveryIndex_strict (K : Set Plane) : StrictMono (recoveryIndex K) :=
  index_strict _

/-- The law is specified by the weak limit, independently of any compactness
subsequence used in proving its existence. -/
def recoveredLaw (K : Set Plane) : ProbabilityMeasure ℝ≥0 :=
  limUnder atTop (selectedLaw K ∘ recoveryIndex K)

/-- The prescribed dyadic subsequence converges, and its unique weak
limit is a minimizing law for the actual almost-sure limit shape. -/
theorem recoveredLaw_spec (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) :
    Tendsto (selectedLaw K ∘ recoveryIndex K) atTop (𝓝 (recoveredLaw K)) ∧
    ∃ ν : AdmissibleLaw, ν.val = recoveredLaw K ∧ limitShape ν = K ∧
      (momentScale ν.val:ℝ) = sInf (realizingMoments K) ∧
      ∀ᵐ w ∂field ν.val, ShapeInclusions K w := by
  obtain ⟨ν,hν,hm,φ,hφ,ht⟩ := selectedLaw_optimal hk hc ho hb _ (recoveryIndex_strict K)
  have h : Tendsto (selectedLaw K ∘ recoveryIndex K) atTop (𝓝 ν.val) := by
    apply tendsto_index (selectedLaw K) hφ ht
    intro f hf
    obtain ⟨ρ,_,_,g,hg,hρ⟩ := selectedLaw_optimal hk hc ho hb f hf
    exact ⟨ρ.val,g,hg,hρ⟩
  have he : recoveredLaw K = ν.val := h.limUnder_eq
  rw [he]
  exact ⟨h,ν,rfl,hν,hm,by rw [← hν]; exact ae_limitShape ν⟩

end ProofAtlas.FPP.Lattice

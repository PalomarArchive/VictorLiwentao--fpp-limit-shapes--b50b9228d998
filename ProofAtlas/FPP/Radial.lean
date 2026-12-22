module

public import ProofAtlas.FPP.Shape

/-!
# Theorem 1.1 for the passage-time ball

At level k+1 the test takes the minimum over the finite mesh rows of
the maximum over rational forms involving at most two signed samples.
In the bounded case its supremum equals the attained minimum of the
four-sample moment scale among *all* admissible laws realizing the body.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ProofAtlas.FPP.Lattice

def phi (K : Set Plane) (k : ℕ) : ℝ := (table k).value k (radial K)

def realizingMoments (K : Set Plane) : Set ℝ :=
  {a | ∃ ν : AdmissibleLaw, limitShape ν = K ∧ (momentScale ν.val : ℝ) = a}

variable {K : Set Plane}

theorem radial_budget (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (B : ℝ) :
    (∀ k, phi K k ≤ B) ↔
      ∃ ν : AdmissibleLaw, limitShape ν = K ∧ (momentScale ν.val : ℝ) ≤ B := by
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  have hrad : Continuous (radial K) := continuous_reciprocal_radius hk hc ho
  unfold phi
  rw [table_covers.budget_iff profile_continuous hrad]
  constructor
  · rintro ⟨a, ha, haB⟩
    obtain ⟨ν, hν, hm⟩ := admissible_of_scale hk hc ho ha
    exact ⟨ν, hν, hm.trans haB⟩
  · rintro ⟨ν, hν, hm⟩
    exact ⟨_, scale_of_admissible hk hc ho hν, hm⟩

/-- The bounded case of (1.3), including actual attainment by an edge law. -/
theorem radial_attainment (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) :
    IsLeast (realizingMoments K) (sSup (range (phi K))) ∧
    Tendsto (phi K) atTop (𝓝 (sSup (range (phi K)))) := by
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  have hrad : Continuous (radial K) := continuous_reciprocal_radius hk hc ho
  obtain ⟨hl, ht⟩ := table_covers.attainment profile_continuous hrad hb
  obtain ⟨ν, hν, hm⟩ := admissible_of_scale hk hc ho hl.1
  refine ⟨⟨⟨ν, hν, hm.antisymm (hl.2 (scale_of_admissible hk hc ho hν))⟩, ?_⟩, ht⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hl.2 (scale_of_admissible hk hc ho hρ)

theorem radial_sup_eq_inf (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) :
    sSup (range (phi K)) = sInf (realizingMoments K) :=
  (radial_attainment hk hc ho hb).1.csInf_eq.symm

/-- Without a realizing law the values tend to positive infinity. -/
theorem radial_divergence (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (h : ¬∃ ν : AdmissibleLaw, limitShape ν = K) :
    Tendsto (phi K) atTop atTop := by
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  have hrad : Continuous (radial K) := continuous_reciprocal_radius hk hc ho
  apply table_covers.diverge profile_continuous hrad
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ν, hν, _⟩ := admissible_of_scale hk hc ho ha
  exact h ⟨ν,hν⟩

/-- Theorem 1.1 for arbitrary compact convex sets. A body outside the
origin-interior class is excluded, with no symmetry assumed of the input. -/
theorem radial_criterion (hk : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν : AdmissibleLaw, limitShape ν = K) ↔
      0 ∈ interior K ∧ BddAbove (range (phi K)) := by
  constructor
  · rintro ⟨ν, hν⟩
    have ho : 0 ∈ interior K := hν ▸ zero_interior_limitShape ν
    refine ⟨ho, (momentScale ν.val : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (radial_budget hk hc ho _).mpr ⟨ν,hν,le_rfl⟩ k
  · rintro ⟨ho,hb⟩
    obtain ⟨ν, hν, _⟩ := (radial_attainment hk hc ho hb).1.1
    exact ⟨ν,hν⟩

end ProofAtlas.FPP.Lattice

module

public import ProofAtlas.FPP.Overlay

/-! # The unexplored region in an exterior exploration
Explore from the complement of a ball. On failure of the origin to
escape, the remaining vertices form a finite set K containing 0. The
event specifying K uses no internal bond of K, so the probability of
reaching the inner endpoint of each exit bond factors exactly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Explore

variable {n : ℕ} {K J : Finset Vertex} {u v : Environment} {p q : Vertex × Vertex}

def regions (n : ℕ) : Finset (Finset Vertex) := (ball n).powerset.filter fun K ↦ 0 ∈ K

theorem mem_regions : K ∈ regions n ↔ K ⊆ ball n ∧ 0 ∈ K := by simp [regions]

def sealed (n : ℕ) (K : Finset Vertex) : Set Environment :=
  explored univ (ball n : Set Vertex)ᶜ (K : Set Vertex)ᶜ

theorem sealed_measurable (n : ℕ) (K : Finset Vertex) : MeasurableSet (sealed n K) :=
  explored_measurable ..

theorem escape_iff (u : Environment) :
    u ∈ escape n ↔ 0 ∈ cluster univ (ball n : Set Vertex)ᶜ u := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,by simpa using hz,h.symm⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z,by simpa using hz,h.symm⟩

theorem sealed_disjoint (n : ℕ) (h : K ≠ J) : Disjoint (sealed n K) (sealed n J) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact h (Finset.coe_injective (compl_injective (Eq.trans (Eq.symm hu) hv)))

theorem sealed_no_escape (hK : K ∈ regions n) : sealed n K ⊆ (escape n)ᶜ := by
  intro u hu he
  change cluster univ _ u = (K : Set Vertex)ᶜ at hu
  rw [escape_iff,hu] at he
  exact he (mem_regions.mp hK).2

theorem escape_compl_eq (n : ℕ) : (escape n)ᶜ = ⋃ K ∈ regions n, sealed n K := by
  classical
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · intro hu
    let C := cluster univ (ball n : Set Vertex)ᶜ u
    let K := (ball n).filter fun x ↦ x ∉ C
    have he : (K : Set Vertex)ᶜ = C := by
      ext x
      simp only [K, mem_compl_iff, Finset.mem_coe, Finset.mem_filter]
      constructor
      · intro h
        by_cases hx : x ∈ ball n
        · exact by_contra fun hxc ↦ h ⟨hx,hxc⟩
        · exact cluster_self (mem_univ x) hx u
      · exact fun hx h ↦ h.2 hx
    have hzero : 0 ∈ K := Finset.mem_filter.mpr ⟨(mem_ball.mpr (by simp [radius])),
      fun h ↦ hu ((escape_iff _).mpr h)⟩
    exact ⟨K,mem_regions.mpr ⟨Finset.filter_subset _ _,hzero⟩,he.symm⟩
  · rintro ⟨K,hK,hu⟩
    exact sealed_no_escape hK hu

theorem sum_sealed (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) :
    ∑ K ∈ regions n, (field ν).real (sealed n K) = 1 - (field ν).real (escape n) := by
  rw [← measureReal_biUnion_finset
    (fun _ _ _ _ h ↦ sealed_disjoint n h) (fun _ _ ↦ sealed_measurable n _),
    ← escape_compl_eq, probReal_compl_eq_one_sub (escape_measurable n)]

def ready (n : ℕ) (K : Finset Vertex) (p : Vertex × Vertex) : Set Environment :=
  sealed n K ∩ connected (K : Set Vertex) 0 p.1

theorem ready_measurable (n : ℕ) (K : Finset Vertex) (p : Vertex × Vertex) :
    MeasurableSet (ready n K p) := (sealed_measurable ..).inter (link_measurable ..)

theorem ready_probability (ν : ProbabilityMeasure ℝ≥0) (n : ℕ) (K : Finset Vertex)
    (p : Vertex × Vertex) : (field ν).real (ready n K p) =
      (field ν).real (sealed n K) * (field ν).real (connected (K : Set Vertex) 0 p.1) := by
  apply localEvent.mul ν (explored_local ..) (connected_local ..)
  simpa only [compl_compl] using touched_disjoint univ (K : Set Vertex)ᶜ

def boundaryBond (p : Vertex × Vertex) : Bond := s(p.1,p.2)

theorem boundary_inj (hp : p ∈ exits K) (hq : q ∈ exits K) (he : boundaryBond p = boundaryBond q) :
    p = q := by
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext h₁ h₂
  · exact False.elim ((mem_exits.mp hq).2.1 (h₁ ▸ (mem_exits.mp hp).1))

theorem ready_opens (hp : p ∈ exits K) (hu : u ∈ ready n K p)
    (hv : v (boundaryBond p) = 0) : joinFields (u,v) ∈ escape n := by
  obtain ⟨hK,hl⟩ := hu
  change cluster univ (ball n : Set Vertex)ᶜ u = (K : Set Vertex)ᶜ at hK
  have hy : p.2 ∈ cluster univ (ball n : Set Vertex)ᶜ u := by
    rw [hK]
    exact (mem_exits.mp hp).2.1
  obtain ⟨z,hz,h⟩ := hy
  have hm (e : Bond) (_ : e ∈ bondsIn univ) (he : u e = 0) :
      joinFields (u,v) e = 0 := by simp [joinFields, he]
  have h₁ := (Link.mono hl (subset_univ _) (v := joinFields (u,v))
    (fun e _ he ↦ by simp [joinFields,he])).snoc (mem_univ p.2) (mem_exits.mp hp).2.2
    (by simp [joinFields, ← show boundaryBond p = s(p.1,p.2) from rfl, hv])
  exact ⟨z,by simpa using hz,h₁.trans (h.symm.mono Subset.rfl hm)⟩


/-- Newly open e, with every other exit bond closed in the auxiliary layer. -/
def activated (T : Finset Bond) (e : Bond) : Set Environment :=
  {v | v e = 0} ∩ (⋃ d ∈ T.erase e, {v | v d = 0})ᶜ

theorem opens_local (e : Bond) : localEvent {e} {v | v e = 0} := by
  refine ⟨measurable_pi_apply _ (measurableSet_singleton _), fun u v h hu ↦ ?_⟩
  exact (h (mem_singleton e)).symm.trans hu

theorem closed_local (T : Finset Bond) :
    localEvent (T : Set Bond) (⋃ d ∈ T, {v | v d = 0})ᶜ := by
  refine ⟨(T.finite_toSet.measurableSet_biUnion (fun e _ ↦ (opens_local e).1)).compl, ?_⟩
  intro u v h hu hv
  obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp hv
  exact hu (mem_biUnion he ((h he).trans hv))

theorem activated_measurable (T : Finset Bond) (e : Bond) : MeasurableSet (activated T e) :=
  (opens_local _).1.inter (closed_local _).1

theorem activated_disjoint {T : Finset Bond} {e d : Bond} (hd : d ∈ T) (hed : e ≠ d) :
    Disjoint (activated T e) (activated T d) :=
  Set.disjoint_left.mpr fun _ he hd' ↦
    he.2 (mem_biUnion (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) hd'.1)

theorem opens_probability (ρ : ProbabilityMeasure ℝ≥0) (e : Bond) :
    (field ρ).real {v | v e = 0} = ρ {0} := by
  have hm : MeasurableSet {x : ℝ≥0 | x = 0} := measurableSet_singleton _
  have h := (field_eval ρ e).measure_eq (p := fun x ↦ x = 0) hm
  change field ρ {v | v e = 0} = ρ.toMeasure {0} at h
  rw [Measure.real,h,← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal]

theorem activated_lower {T : Finset Bond} (ρ : ProbabilityMeasure ℝ≥0) (e : Bond)
    (hT : (T.card : ℝ) * ρ {0} ≤ 1/2) :
    (ρ {0} : ℝ) / 2 ≤ (field ρ).real (activated T e) := by
  have hd : Disjoint ({e} : Set Bond) (T.erase e : Set Bond) := by simp
  rw [activated,localEvent.mul ρ (opens_local _) (closed_local _) hd, opens_probability]
  have hunion := measureReal_biUnion_finset_le (μ := field ρ) (T.erase e)
    (fun d ↦ {v | v d = 0})
  simp_rw [opens_probability,Finset.sum_const,nsmul_eq_mul] at hunion
  have hle : ((T.erase e).card : ℝ) * ρ {0} ≤ 1/2 := by
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_erase_le ..)) (NNReal.coe_nonneg _)) hT
  have hm : MeasurableSet (⋃ d ∈ T.erase e, {v : Environment | v d = 0}) :=
    (T.erase e).finite_toSet.measurableSet_biUnion (fun d _ ↦ (opens_local d).1)
  rw [probReal_compl_eq_one_sub hm]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _)

end Explore

end ProofAtlas.FPP.Lattice

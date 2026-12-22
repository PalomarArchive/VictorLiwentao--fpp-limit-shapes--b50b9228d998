module

public import ProofAtlas.FPP.Occurrence

/-! # Finite rejection and the exact extended-real identity (1.3) -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

/-- Closed systems in reciprocal-radius coordinates, with rational normals
generated from the level alone. -/
def feasibleProfiles (k : ℕ) (B : ℝ) : Set (Grid (k+1) → ℝ) :=
  ⋃ F ∈ family (k+1), ⋂ z ∈ F, {g | ∑ p, (z p:ℝ) * g p ≤ B}

theorem feasibleProfiles_closed (k : ℕ) (B : ℝ) :
    IsClosed (feasibleProfiles k B) := by
  apply isClosed_biUnion_finset
  intro F _
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (by fun_prop) continuous_const

theorem test_nonneg (K : Set Plane) (k : ℕ) : 0 ≤ test K k := by
  rw [test_eq_phi,phi,Test.value,Finset.le_inf'_iff]
  exact fun _ _ ↦ rowValue_nonneg (by positivity) _ _ _

theorem test_le_iff (K : Set Plane) (k : ℕ) (B : ℝ) :
    test K k ≤ B ↔ ∃ F ∈ family (k+1), ∀ z ∈ F, radialSum K k z ≤ B := by
  rw [test,Finset.inf'_le_iff]
  constructor
  · rintro ⟨F,_,h⟩
    exact ⟨F.val,F.property,(Finset.sup'_le_iff ..).mp h⟩
  · rintro ⟨F,hF,h⟩
    exact ⟨⟨F,hF⟩,Finset.mem_attach _ _,(Finset.sup'_le_iff ..).mpr h⟩

theorem test_feasible (K : Set Plane) (k : ℕ) (B : ℝ) :
    test K k ≤ B ↔
    (fun p ↦ (ProofAtlas.FPP.radius K (direction (Nat.succ_pos k) p))⁻¹) ∈
      feasibleProfiles k B := by
  simp only [test_le_iff, feasibleProfiles,mem_iUnion,mem_iInter,mem_ofPred_eq,
    radialSum,div_eq_mul_inv,exists_prop]

variable {K : Set Plane}

/-- If the stipulated budget is impossible, one specific finite family
already refutes it, with a failing linear inequality in each alternative. -/
theorem finite_rejection (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K) (B : ℝ) :
    (¬∃ m ∈ shapeMoments K, m ≤ B) ↔
      ∃ k : ℕ, ∀ F ∈ family (k+1), ∃ z ∈ F, B < radialSum K k z := by
  rw [← shape_budget hk hc ho]
  simp only [test_le_iff]
  push Not
  rfl

/-- The least possible four-sample moment scale, with value infinity if
there are no admissible realizations. -/
def optimalScale (K : Set Plane) : ℝ≥0∞ :=
  ⨅ ν : AdmissibleLaw, ⨅ _ : ∀ᵐ w ∂field ν.val, ShapeInclusions K w,
    (momentScale ν.val : ℝ≥0∞)

theorem extended_moment (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K) :
    Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop
      (𝓝 (⨆ k, ENNReal.ofReal (test K k))) ∧
    (⨆ k, ENNReal.ofReal (test K k)) = optimalScale K ∧
    (optimalScale K ≠ ∞ → ∃ ν : AdmissibleLaw,
      (∀ᵐ w ∂field ν.val, ShapeInclusions K w) ∧ (momentScale ν.val : ℝ≥0∞) = optimalScale K) := by
  let L := ⨆ k, ENNReal.ofReal (test K k)
  have hu : L ≤ optimalScale K := by
    refine le_iInf fun ν ↦ le_iInf fun hv ↦ iSup_le fun k ↦ ?_
    have hmem : (momentScale ν.val:ℝ) ∈ shapeMoments K :=
      ⟨ν.val,ν.property.2,ν.property.1,hv,rfl⟩
    have ht := (shape_budget hk hc ho _).mpr ⟨_,hmem,le_rfl⟩ k
    exact (ENNReal.ofReal_le_ofReal ht).trans_eq ENNReal.ofReal_coe_nnreal
  have bound {a : ℝ≥0∞} (h : Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop (𝓝 a)) :
      a ≤ L := le_of_tendsto h (Eventually.of_forall fun k ↦ le_iSup (fun j ↦ ENNReal.ofReal (test K j)) k)
  rcases optimal_moment hk hc ho with ⟨_,hm,_,ht⟩ | ⟨_,_,ht⟩
  · have hv : Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop
        (𝓝 (ENNReal.ofReal (sSup (range (test K))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ht
    obtain ⟨ν,hν,hf,hv',he⟩ := hm.1
    let ρ : AdmissibleLaw := ⟨ν,hf,hν⟩
    rw [← he, ENNReal.ofReal_coe_nnreal] at hv
    have hl : optimalScale K ≤ (momentScale ν:ℝ≥0∞) :=
      iInf_le_of_le ρ (iInf_le_of_le hv' le_rfl)
    have heq : (momentScale ν:ℝ≥0∞) = L := (bound hv).antisymm (hu.trans hl)
    have heq' := hu.antisymm (hl.trans heq.le)
    rw [heq] at hv
    exact ⟨hv,heq',fun _ ↦ ⟨ρ,hv',heq.trans heq'⟩⟩
  · have hv : Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp ht
    have he : L = ∞ := top_unique (bound hv)
    have he' : optimalScale K = ∞ := top_unique (he.ge.trans hu)
    rw [← he] at hv
    exact ⟨hv,he.trans he'.symm,fun h ↦ (h he').elim⟩

end ProofAtlas.FPP.Lattice

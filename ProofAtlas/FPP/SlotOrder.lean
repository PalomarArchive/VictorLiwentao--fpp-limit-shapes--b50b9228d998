module

public import ProofAtlas.FPP.LayerSlots
public import ProofAtlas.FPP.Dimension
public import ProofAtlas.FPP.Cone

/-!
# Sorting, enlarging and projecting lists of directions in §6

The affine parameter box uses a pair of slots for each jump and one
final slot for the common height. Every shorter list of distinct samples
admits an order-preserving completion after sorting. Projection to a
sublist is Lipschitz, and preserves full realizability of a product box.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory Function
open scoped NNReal ENNReal

variable {d k j : ℕ}

/-- The closed target box in the original order of the observations. -/
def RadialBox (k : ℕ) (S : Fin d → ℝ) (ε : ℝ≥0) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ ∀ y ∈ Icc a b,
    (∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧
      (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+ε)) ∧
      ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i) ∧
    (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) ∧
      ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i)

namespace Layers

def slotIndex : Slot j → Fin (2*j+1)
  | none => 0
  | some (.inl i) => ⟨2*j-2*i.val, by omega⟩
  | some (.inr i) => ⟨2*j-2*i.val-1, by omega⟩

theorem slotIndex_bijective (j : ℕ) : Bijective (slotIndex (j:=j)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (_|⟨i|i⟩) (_|⟨r|r⟩) h <;>
      simp [slotIndex,Fin.ext_iff] at h ⊢ <;> omega
  · simp [Slot,two_mul]

theorem ordered_of_sorted {T : Fin (2*j+1) → ℝ}
    (hp : ∀ i, T i ∈ Icc (0:ℝ) 1) (ht : StrictMono T) :
    Ordered (T ∘ slotIndex) := by
  have h (i r : Slot j) (h : (slotIndex i).val < (slotIndex r).val) :
      contactThreshold (T (slotIndex i)) < contactThreshold (T (slotIndex r)) :=
    contactThreshold_strict (hp _) (hp _) (ht h)
  refine ⟨fun _ => hp _, fun i => h _ _ ?_, fun i r hir => h _ _ ?_, fun i => h _ _ ?_⟩
  · simp [slotIndex,even,odd]
  · simp [slotIndex,even,odd]; omega
  · simp [slotIndex,even]; omega

theorem complete_slots {S : Fin d → ℝ} (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Injective S)
    (hd : d ≤ 2*j+1) :
    ∃ T : Slot j → ℝ, Ordered T ∧ ∃ e : Fin d ↪ Slot j, ∀ i, T (e i) = S i := by
  classical
  have hsub : range S ⊆ Icc (0:ℝ) 1 := range_subset_iff.mpr hs
  have hc : (range S).ncard ≤ 2*j+1 := by simpa [ncard_range_of_injective hi] using hd
  obtain ⟨U,hu,hU,hc⟩ := (Icc_infinite zero_lt_one).exists_superset_ncard_eq hsub
    (finite_range _) hc
  have hf := finite_of_ncard_pos (show 0 < U.ncard by omega)
  let s := hf.toFinset
  have he : (s : Set ℝ) = U := hf.coe_toFinset
  have hs' : s.card = 2*j+1 := by rw [← ncard_coe_finset,he,hc]
  let f := s.orderEmbOfFin hs'
  have hr : range f = U := (Finset.range_orderEmbOfFin s hs').trans he
  have hm (i) : f i ∈ Icc (0:ℝ) 1 := hU (hr ▸ mem_range_self i)
  have hex (i) : ∃ a : Slot j, f (slotIndex a) = S i := by
    have h : S i ∈ range f := hr.symm ▸ hu (mem_range_self i)
    obtain ⟨r,hr⟩ := h
    obtain ⟨a,ha⟩ := (slotIndex_bijective j).2 r
    exact ⟨a, by rw [ha,hr]⟩
  choose e he using hex
  have hie : Injective e := by
    intro i r hir
    apply hi
    rw [← he i,← he r,hir]
  exact ⟨_,ordered_of_sorted hm f.strictMono,⟨e,hie⟩,he⟩

theorem BoxRealized.project {S : Fin d → ℝ} {T : Slot j → ℝ} {ε : ℝ≥0}
    (h : BoxRealized T ε) (e : Fin d ↪ Slot j) (he : ∀ i, T (e i) = S i) :
    RadialBox (j+1) S ε := by
  classical
  obtain ⟨a,b,hab,h⟩ := h
  refine ⟨a ∘ e,b ∘ e,fun i => hab _,fun y hy => ?_⟩
  let z := Function.extend e y a
  have hez (i) : z (e i) = y i := e.injective.extend_apply y a i
  have hbox (r) : a r ≤ z r ∧ z r ≤ b r := by
    by_cases hr : ∃ i, e i = r
    · obtain ⟨i,rfl⟩ := hr
      rw [hez]
      exact ⟨hy.1 i,hy.2 i⟩
    rw [show z r = _ from Function.extend_apply' y a r hr]
    exact ⟨le_rfl,(hab r).le⟩
  obtain ⟨⟨ν,hf,hb,hν⟩,μ,hm,hμ⟩ := h z ⟨fun i => (hbox i).1,fun i => (hbox i).2⟩
  refine ⟨⟨ν,hf,hb,fun i => ?_⟩,μ,hm,fun i => ?_⟩
  · rw [gauge_limitShape,← he i,hν,hez]
  · rw [gauge_limitShape,← he i,hμ,hez]

end Layers

theorem RadialBox.dimH {S : Fin d → ℝ} {ε : ℝ≥0} (h : RadialBox k S ε) :
    dimH (radialData k S) = d := by
  obtain ⟨a,b,hab,h⟩ := h
  let U := Set.pi univ fun i => Ioo (a i) (b i)
  have ho : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hu : U.Nonempty := by
    choose y hy using fun i => exists_between (hab i)
    exact ⟨y,mem_univ_pi.mpr hy⟩
  have hs : U ⊆ radialData k S := by
    intro y hy
    have ht := mem_univ_pi.mp hy
    obtain ⟨ν,hf,_,he⟩ := (h y ⟨fun i => (ht i).1.le,fun i => (ht i).2.le⟩).1
    exact ⟨ν,hf,(funext he).symm⟩
  rw [Real.dimH_of_nonempty_interior (hu.mono (interior_maximal hs ho)),
    Module.finrank_fin_fun]

theorem radialData_project_dimH_le {m : ℕ} (k : ℕ) (S : Fin d → ℝ) (e : Fin m → Fin d) :
    dimH (radialData k (S ∘ e)) ≤ dimH (radialData k S) := by
  let f := fun y : Fin d → ℝ => y ∘ e
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y (e i)
  refine (dimH_mono ?_).trans (hf.dimH_image_le (radialData k S))
  rintro y ⟨ν,hν,rfl⟩
  exact ⟨_,⟨ν,hν,rfl⟩,rfl⟩

end ProofAtlas.FPP.Lattice

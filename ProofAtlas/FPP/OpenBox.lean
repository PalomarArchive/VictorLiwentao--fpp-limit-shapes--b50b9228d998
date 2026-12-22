module

public import ProofAtlas.FPP.LayerFaces
public import ProofAtlas.FPP.NoisyBox

/-!
# A common box of prescribed observations for finite and smooth laws

There are two observations per jump plus the last observation. The
argument applies to the actual coupled laws on the unit interval, and
independently to the family obtained by adding a smooth noise variable.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice
open MeasureTheory Set
open scoped NNReal ENNReal

theorem SmoothDensity.mono {ν : ProbabilityMeasure ℝ≥0} {M N : ℝ≥0}
    (h : SmoothDensity ν M) (h' : M ≤ N) : SmoothDensity ν N := by
  obtain ⟨g,hg,hg',ht,he⟩ := h
  exact ⟨g,hg,hg',ht.trans (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr h')),he⟩

namespace Layers

variable {j : ℕ} {S : Slot j → ℝ} {ε : ℝ≥0}

theorem Plan.cap_room (D : Plan S ε) : cap D.H D.u < 1 + ε := by
  rw [cap,add_assoc]
  exact add_lt_add_right D.room 1

theorem Plan.realize (D : Plan S ε) : BoxRealized S ε := by
  obtain ⟨δ,hδ,hd⟩ := exists_pos_add_of_lt' D.cap_room
  obtain ⟨σ,hσ,hσ',A,B,hAB,hm⟩ := noisy_box (g := samplesNoisy S)
    hδ D.input_gap D.output_gap D.continuous_samples
    (fun _ hs => D.continuous_noisy_samples hs)
    D.lower_face D.upper_face (fun _ hs x _ i => sample_comparison S hs x i)
  refine ⟨A,B,hAB,fun y hy => ?_⟩
  obtain ⟨⟨x,hx,he⟩,⟨z,hz,he'⟩⟩ := hm y hy
  constructor
  · refine ⟨law (base x) (size x) (prob x),few_atoms _ _ _,?_,fun i => congrFun he i⟩
    filter_upwards [law_mem (base x) (size x) (prob x)] with t ht
    exact ⟨ht.1,ht.2.trans ((D.cap_le hx).trans D.cap_room.le)⟩
  · refine ⟨noisy (base z) (size z) (prob z) hσ,(noisy_smooth _ _ _ hσ).mono ?_,?_⟩
    · exact (add_le_add (D.cap_le hz) hσ'.le).trans_eq hd
    intro i
    have he'' := congrFun he' i
    rwa [samplesNoisy,dite_eq_left hσ] at he''

/-- Two independent outputs per jump and one from the common base.
Every point of the same nondegenerate box is achieved by each family. -/
theorem open_box (hS : Ordered S) (hε : 0 < ε) : BoxRealized S ε := by
  obtain ⟨D⟩ := hS.plan hε
  exact D.realize

end Layers
end ProofAtlas.FPP.Lattice

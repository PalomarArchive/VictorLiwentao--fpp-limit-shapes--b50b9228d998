module

public import ProofAtlas.FPP.Junction
public import ProofAtlas.FPP.Cylinder
public import ProofAtlas.FPP.CellIndependence

/-! # Locality of the oriented crossing event and independence of separated blocks -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProofAtlas.FPP.Lattice.Oriented.Mesh

variable (d : Mesh)

theorem good_measurable (o : Vertex) : MeasurableSet (d.Good o) := by
  have hs (x : Vertex) : Measurable (shift x) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hr : Measurable reflect := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact ((tube_measurable d.n d.k 3).preimage (hr.comp (hs o))).inter
    ((tube_measurable d.n d.k (d.q+3)).preimage (hs (o + d.launch)))

theorem good_shift (ν : ProbabilityMeasure ℝ≥0) (o : Vertex) :
    field ν (d.Good o)ᶜ = field ν (d.Good 0)ᶜ := by
  have he : d.Good o = shift o ⁻¹' d.Good 0 := by
    ext w
    simp only [Good, mem_preimage, mem_ofPred_eq, shift_comp, zero_add, add_zero]
  rw [he, ← preimage_compl]
  exact (shift_measurePreserving ν o).measure_preimage (d.good_measurable 0).compl.nullMeasurableSet

private theorem frame_congr {b B : ℕ} {w v : Environment} (h : EqOn w v (boxEdges B))
    {a : Vertex} (swap : Bool) (ha : radius a + b ≤ B) :
    EqOn (w ∘ reindex (frame a swap false)) (v ∘ reindex (frame a swap false)) (boxEdges b) := by
  rintro e ⟨x,y,hx,hy,hd,rfl⟩
  have hm (p : Vertex) (hp : radius p ≤ b) : radius (frame a swap false p) ≤ B :=
    (frame_radius _ _ _ _).trans ((Nat.add_le_add_left hp _).trans ha)
  exact h (show reindex (frame a swap false) s(x,y) ∈ boxEdges B from
    ⟨_,_,hm x hx, hm y hy, (frame_taxicab _ _ _ _ _).trans hd, rfl⟩)

theorem good_congr (o : Vertex) {w v : Environment}
    (h : EqOn w v (shiftedEdges ((8*d.q+60)*d.n) o)) : w ∈ d.Good o ↔ v ∈ d.Good o := by
  have hh : EqOn (shift o w) (shift o v) (boxEdges ((8*d.q+60)*d.n)) :=
    fun _ he => h (mem_image_of_mem _ he)
  have hl : radius d.launch ≤ 20*d.n := by
    have := d.hkn
    unfold radius launch
    omega
  simp only [Good, mem_ofPred_eq, ← shift_comp]
  refine and_congr (tube_congr d.hkn (frame_congr hh true ?_))
    (tube_congr d.hkn (frame_congr hh false ?_))
  · simp [radius]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.add_mul (8*d.q) 60, Nat.add_mul (8*(d.q+3)) 2, Nat.mul_add, Nat.add_mul]
    omega

theorem good_continuous (o : Vertex) :
    Continuous (fun p : ℝ≥0 => field (twoPoint p).val (d.Good o)ᶜ) := by
  have hf : (shiftedEdges ((8*d.q+60)*d.n) o).Finite := (boxEdges_finite _).image _
  refine twoPoint_cylinder hf.toFinset (d.good_measurable o).compl (fun w v h => ?_)
  exact not_congr (d.good_congr o fun e he => h e (hf.mem_toFinset.mpr he))

theorem good_indep (ν : ProbabilityMeasure ℝ≥0) {I : Type*} (v : I → Vertex)
    (hd : ∀ i j, i ≠ j → 2*((8*d.q+60)*d.n) < radius (v i-v j)) :
    iIndepSet (fun i => (d.Good (v i))ᶜ) (field ν) := by
  apply localEvent.indep (S := fun i => shiftedEdges ((8*d.q+60)*d.n) (v i)) ν
  · exact fun i => ⟨(d.good_measurable _).compl, fun _ _ h =>
      (not_congr (d.good_congr _ h)).mp⟩
  · exact fun i j h => shiftedEdges_disjoint (hd i j h)

end ProofAtlas.FPP.Lattice.Oriented.Mesh

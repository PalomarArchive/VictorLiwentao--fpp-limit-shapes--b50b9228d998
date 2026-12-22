module

public import ProofAtlas.FPP.Junction
public import ProofAtlas.FPP.TubeLimit
public import ProofAtlas.FPP.CrossingEvents

/-!
# High probability of the oriented mesh junctions

The two crossings may share edges. Only a union bound is needed.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented

theorem Mesh.miss_le (d : Mesh) (o : Vertex) (ν : ProbabilityMeasure ℝ≥0) :
    field ν (d.Good o)ᶜ ≤
      field ν {w | ¬Tube d.n d.k 3 w} + field ν {w | ¬Tube d.n d.k (d.q+3) w} := by
  let A := {w | Tube d.n d.k 3 w}
  let B := {w | Tube d.n d.k (d.q+3) w}
  have hm := (reflect_preserving ν).comp (shift_measurePreserving ν o)
  have he : (d.Good o)ᶜ = (reflect ∘ shift o) ⁻¹' Aᶜ ∪ shift (o + d.launch) ⁻¹' Bᶜ := by
    ext w
    exact not_and_or
  rw [he]
  exact (measure_union_le _ _).trans_eq (congrArg₂ (· + ·)
    (hm.measure_preimage (tube_measurable ..).compl.nullMeasurableSet)
    ((shift_measurePreserving ν _).measure_preimage
      (tube_measurable ..).compl.nullMeasurableSet))

theorem high_mesh_at {p : ℝ≥0} {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (h : RightLimit p b)
    (q : ℕ) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ d : Mesh, d.n = n ∧ d.k = ⌊b*n⌋₊ ∧ d.q = q ∧
      ∀ o, field (twoPoint p).val (d.Good o)ᶜ < δ := by
  obtain ⟨η,hη,hδ⟩ := exists_between hd
  have hh := ENNReal.half_pos hη.ne'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/b)),
    high_tube h hb hb' (m := 3) le_rfl hh,
    high_tube h hb hb' (m := q+3) (by omega) hh] with n hn h₁ h₂
  have hk : 0 < ⌊b*n⌋₊ := Nat.floor_pos.mpr (by rw [mul_comm]; exact (div_le_iff₀ hb).mp hn)
  have hkn : ⌊b*n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hb'
  let d : Mesh := ⟨n,⌊b*n⌋₊,q,hk,hkn⟩
  refine ⟨d,rfl,rfl,rfl,fun o => ?_⟩
  exact lt_of_le_of_lt ((d.miss_le o _).trans
    ((add_le_add h₁.le h₂.le).trans_eq (ENNReal.add_halves η))) hδ


private theorem lt_on_left {p : ℝ≥0} (hp : 0 < p)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Continuous f) {δ : ℝ≥0∞} (hδ : f p < δ) :
    ∃ r : ℝ≥0, r < p ∧ f r < δ := by
  have : NeBot (𝓝[<] p) := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  have hlt : ∀ᶠ r in 𝓝[<] p, r < p := self_mem_nhdsWithin
  exact (hlt.and ((hf.continuousWithinAt (s := Iio p)).eventually (gt_mem_nhds hδ))).exists

/-- A fixed good junction only involves finitely many bonds. The strict
probability estimate persists at some smaller open-edge probability. -/
theorem high_mesh {p : ℝ≥0} {b : ℝ} (hp : 0 < p) (hb : 0 < b) (hb' : b ≤ 1)
    (h : RightLimit p b) (q : ℕ) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ d : Mesh, d.n = n ∧ d.k = ⌊b*n⌋₊ ∧ d.q = q ∧
      ∃ r : ℝ≥0, r < p ∧ field (twoPoint r).val (d.Good 0)ᶜ < δ := by
  filter_upwards [high_mesh_at hb hb' h q hd] with n hn
  obtain ⟨d,hdn,hdk,hdq,hg⟩ := hn
  exact ⟨d,hdn,hdk,hdq,lt_on_left hp (d.good_continuous 0) (hg 0)⟩

end ProofAtlas.FPP.Lattice.Oriented

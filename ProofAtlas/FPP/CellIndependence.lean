module

public import ProofAtlas.FPP.Crossing

/-! # Product independence on disjoint enlarged cells -/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- A measurable event depending only on the bonds in a given set. -/
def localEvent (S : Set Bond) (E : Set (Bond → ℝ≥0)) : Prop :=
  MeasurableSet E ∧ ∀ w w', Set.EqOn w w' S → w ∈ E → w' ∈ E

theorem localEvent.factor {S : Set Bond} {E : Set (Bond → ℝ≥0)} (h : localEvent S E) :
    ∃ A : Set (S → ℝ≥0), MeasurableSet A ∧ E = (fun w i => w i.val) ⁻¹' A := by
  classical
  let fill (u : S → ℝ≥0) (e : Bond) := if he : e ∈ S then u ⟨e, he⟩ else 0
  have hm : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ S
    · simpa only [fill, dite_eq_left he] using
        (measurable_pi_apply (a := (⟨e, he⟩ : S)) (X := fun _ : S => ℝ≥0))
    · simp only [fill, dite_eq_right he]
      exact measurable_const
  refine ⟨fill ⁻¹' E, h.1.preimage hm, ?_⟩
  ext w
  have heq : Set.EqOn w (fill (fun i => w i.val)) S := by
    intro e he
    simp [fill, he]
  exact ⟨h.2 _ _ heq, h.2 _ _ heq.symm⟩

theorem localEvent.indep {ι : Type*} {S : ι → Set Bond} {E : ι → Set (Bond → ℝ≥0)}
    (ν : ProbabilityMeasure ℝ≥0) (h : ∀ i, localEvent (S i) (E i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepSet E (field ν) := by
  classical
  rw [iIndepSet_iff_meas_biInter (fun i => (h i).1)]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let T := ⋃ j ∈ s, S j
    let F := ⋂ j ∈ s, E j
    have hdis : Disjoint (S i) T := by
      simp only [T, Set.disjoint_iUnion_right]
      exact fun j hj => hd (by rintro rfl; exact hi hj)
    have hF : localEvent T F := by
      refine ⟨MeasurableSet.biInter s.countable_toSet (fun j _ => (h j).1), ?_⟩
      intro w w' he hw
      exact Set.mem_iInter₂.mpr (fun j hj => (h j).2 w w'
        (fun _ ha => he (Set.mem_biUnion hj ha)) (Set.mem_iInter₂.mp hw j hj))
    obtain ⟨A, hA, heA⟩ := (h i).factor
    obtain ⟨B, hB, heB⟩ := hF.factor
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    change field ν (E i ∩ F) = field ν (E i) * field ν F
    rw [heA, heB]
    exact ((field_indep ν).indepFun_set _ _ hdis
      (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul A B hA hB

theorem enlarged_translate_iff (H ℓ : ℕ) (i x : Vertex) :
    base ℓ i + x ∈ enlarged H ℓ i ↔ x ∈ enlarged H ℓ 0 := by
  simp only [enlarged, window, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, base,
    Prod.fst_zero, Prod.snd_zero, zero_mul, add_mul, one_mul]
  omega

theorem bondsIn_disjoint {U V : Set Vertex} (h : Disjoint U V) :
    Disjoint (bondsIn U) (bondsIn V) := by
  refine Set.disjoint_left.mpr ?_
  rintro e ⟨x, hx, y, hy, he⟩ ⟨x', hx', y', hy', he'⟩
  rcases Sym2.eq_iff.mp (show s(x,y) = s(x',y') from he.trans he'.symm) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.disjoint_left.mp h hx hx'
  · exact Set.disjoint_left.mp h hx hy'

theorem badCell_local (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) (i : Vertex) :
    localEvent (bondsIn (enlarged H ℓ i)) (badCell H ℓ q δ i) := by
  refine ⟨(crossing_closed _ _ _ _).measurableSet.preimage
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _), ?_⟩
  intro w w' he
  have hw : Set.EqOn (shift (base ℓ i) w) (shift (base ℓ i) w')
      (bondsIn (enlarged H ℓ 0)) := by
    rintro e ⟨x, hx, y, hy, rfl⟩
    apply he
    exact ⟨_, (enlarged_translate_iff H ℓ i x).mpr hx,
      _, (enlarged_translate_iff H ℓ i y).mpr hy, rfl⟩
  unfold badCell crossing
  simp only [Set.mem_preimage, Set.mem_iUnion₂]
  rintro ⟨x, hx, y, hy, l, hp, hb⟩
  refine ⟨x, hx, y, hy, l, hp, ?_⟩
  rw [← List.map_congr_left (fun e he => hw (hp.edges e he))]
  exact hb

theorem badCell_indep (ν : ProbabilityMeasure ℝ≥0) (H : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) (a : Colors H) :
    iIndepSet (fun i : {i // color H i = a} => badCell H ℓ q δ i.val) (field ν) := by
  refine localEvent.indep (S := fun i : {i // color H i = a} => bondsIn (enlarged H ℓ i.val))
    ν (fun i => badCell_local H ℓ q δ i.val) ?_
  intro i j hij
  exact bondsIn_disjoint (enlarged_disjoint hℓ (fun h => hij (Subtype.ext h))
    (i.property.trans j.property.symm))

/-- Simultaneous Borel–Cantelli estimate in the actual i.i.d. field. -/
theorem ae_few_bad_cells (ν : ProbabilityMeasure ℝ≥0) (H : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) (e : ℕ)
    (rare : field ν (crossing H ℓ q δ) ≤ ((4 * Fintype.card (Colors H) : ℝ≥0∞)⁻¹) ^ e) :
    ∀ᵐ w ∂field ν, ∀ᶠ k in atTop, ∀ s ∈ starts H k 0,
      e * (badStarts (badCell H ℓ q δ) s w).card < Fintype.card (Colors H) * k := by
  apply ae_few_bad_starts (badCell_indep ν H hℓ q δ) _
    (fun k => starts H k 0) (fun k => starts_count H k 0) (fun k => starts_size H k 0)
  exact fun i => (badCell_measure ν H ℓ q δ i).trans_le rare

end ProofAtlas.FPP.Lattice

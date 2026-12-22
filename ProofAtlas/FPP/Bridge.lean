module

public import ProofAtlas.FPP.Statement
public import ProofAtlas.FPP.Occurrence
public import ProofAtlas.FPP.SharpDimension
public import ProofAtlas.FPP.InfiniteInterpolation
public import ProofAtlas.FPP.InfiniteSupport
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# From the library to the statements of `Challenge.lean`

The statements in `Challenge.lean` use only the definitions of `Statement`. Here we prove that
these definitions agree with the ones in the other modules and derive the eight theorems. The
library works with walks given by lists of edges in growing boxes, with laws normalized to have
moment one, and with the limit shape as the unit ball of the time constant.
-/

public noncomputable section

namespace FirstPassageShapes

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal Pointwise
open ProofAtlas.FPP.Lattice (Route Trip Link AdmissibleLaw limitShape ShapeInclusions)

/-! ### Walks -/

theorem route_of_walk {x y : Vertex} (p : lattice.Walk x y) :
    ∃ l, Route univ x y l ∧ l.Perm p.edges := by
  induction p with
  | nil => exact ⟨[], Route.stay (mem_univ _), by simp⟩
  | cons h p ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [s(_, _)], ProofAtlas.FPP.Lattice.Rounding.append_routes
      ((Route.stay (mem_univ _)).snoc (mem_univ _) h) hl, ?_⟩
    rw [SimpleGraph.Walk.edges_cons]
    exact (List.perm_append_singleton _ _).trans (hp.cons _)

theorem walk_of_route {U : Set Vertex} {x y : Vertex} {l : List Bond} (h : Route U x y l) :
    ∃ p : lattice.Walk x y, l.Perm p.edges := by
  induction h with
  | stay => exact ⟨.nil, by simp⟩
  | @snoc y z l _ _ hadj ih =>
    obtain ⟨p, hp⟩ := ih
    have ha : lattice.Adj y z := hadj
    refine ⟨p.concat ha, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
    exact (hp.cons _).trans (List.perm_append_singleton _ _).symm

theorem trip_of_route {U : Set Vertex} {x y : Vertex} {l : List Bond} (h : Route U x y l)
    (w : Bond → ℝ≥0) : ∃ b, Trip b w x y (l.map w).sum := by
  induction h with
  | stay => exact ⟨_, Trip.stay le_rfl⟩
  | @snoc y z l _ _ hadj ih =>
    obtain ⟨b, hb⟩ := ih
    let d := max b (max (ProofAtlas.FPP.Lattice.radius y) (ProofAtlas.FPP.Lattice.radius z))
    have hs : Trip d w y z (w s(y, z)) :=
      Trip.step (by unfold d; omega) (by unfold d; omega) hadj
    refine ⟨d, ?_⟩
    rw [List.map_cons, List.sum_cons, add_comm]
    exact (hb.enlarge (le_max_left _ _)).append hs

theorem passageTime_eq (w : Bond → ℝ≥0) (z : Vertex) :
    passageTime w z = ProofAtlas.FPP.Lattice.passageTime z w := by
  unfold passageTime ProofAtlas.FPP.Lattice.passageTime
  rw [iInf]
  congr 1
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨l, hl, hp⟩ := route_of_walk p
    obtain ⟨b, hb⟩ := trip_of_route hl w
    refine ⟨b, ?_⟩
    rw [(hp.map w).sum_eq] at hb
    exact hb
  · rintro ⟨b, hb⟩
    obtain ⟨l, hl, rfl⟩ := ProofAtlas.FPP.Lattice.Rounding.trip_to_route hb
    obtain ⟨p, hp⟩ := walk_of_route hl
    exact ⟨p, (hp.map w).sum_eq.symm⟩

/-! ### The percolation threshold -/

theorem link_iff (p : ℝ≥0) (u : Bond → ℝ) (z : Vertex) :
    Link univ (ProofAtlas.FPP.Lattice.openMark p ∘ u) 0 z ↔
      ∃ q : lattice.Walk 0 z, ∀ e ∈ q.edges, u e ≤ p := by
  have h (e : Bond) : (ProofAtlas.FPP.Lattice.openMark p ∘ u) e = 0 ↔ u e ≤ p := by
    simp [ProofAtlas.FPP.Lattice.openMark]
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨q, hq⟩ := walk_of_route hl
    exact ⟨q, fun e he => (h e).mp (hp e (hq.mem_iff.mpr he))⟩
  · rintro ⟨q, hq⟩
    obtain ⟨l, hl, hp⟩ := route_of_walk q
    exact ⟨l, hl, fun e he => (h e).mpr (hq e (hp.mem_iff.mp he))⟩

theorem infinite_iff (S : Set Vertex) :
    S.Infinite ↔ ∀ n : ℕ, ∃ z, n ≤ ProofAtlas.FPP.Lattice.radius z ∧ z ∈ S := by
  constructor
  · intro h n
    by_contra! hn
    refine h ((ProofAtlas.FPP.Lattice.Rounding.square n).finite_toSet.subset fun z hz => ?_)
    exact ProofAtlas.FPP.Lattice.Rounding.mem_square.mpr
      (le_of_not_ge fun h => hn z h hz)
  · intro h hf
    obtain ⟨z, hz, hm⟩ := h (hf.toFinset.sup ProofAtlas.FPP.Lattice.radius + 1)
    exact (Nat.lt_of_succ_le hz).not_ge
      (Finset.le_sup (f := ProofAtlas.FPP.Lattice.radius) (hf.mem_toFinset.mpr hm))

theorem percolation_eq : percolation = ProofAtlas.FPP.Lattice.theta := by
  funext p
  have h : {u : Bond → ℝ | {z | ∃ q : lattice.Walk 0 z, ∀ e ∈ q.edges, u e ≤ p}.Infinite} =
      {u | ProofAtlas.FPP.Lattice.openMark p ∘ u ∈ ProofAtlas.FPP.Lattice.infiniteCluster} := by
    ext u
    simp only [mem_ofPred_eq, infinite_iff, ProofAtlas.FPP.Lattice.infiniteCluster, link_iff]
  rw [percolation, h]
  rfl

theorem criticalProbability_eq :
    criticalProbability = ProofAtlas.FPP.Lattice.bondThreshold := by
  unfold criticalProbability
  rw [percolation_eq]
  rfl

/-! ### Limit shapes -/

theorem fourMoment_eq : fourMoment = ProofAtlas.FPP.momentSq := rfl

theorem environment_eq : environment = ProofAtlas.FPP.Lattice.field := rfl

theorem reached_eq : reached = ProofAtlas.FPP.Lattice.wetRegion := by
  funext w t
  unfold reached
  simp only [passageTime_eq]
  rfl

theorem convergesTo_iff (w : Bond → ℝ≥0) (K : Set Plane) :
    ConvergesTo w K ↔ ShapeInclusions K w := by
  unfold ConvergesTo
  rw [reached_eq]
  rfl

theorem admissible_iff (ν : ProbabilityMeasure ℝ≥0) :
    Admissible ν ↔ ProofAtlas.FPP.momentSq ν ≠ ∞ ∧
      ν {0} < ProofAtlas.FPP.Lattice.bondThreshold := by
  unfold Admissible
  rw [criticalProbability_eq]
  rfl

theorem isLimitShape_iff (ν : ProbabilityMeasure ℝ≥0) (K : Set Plane) :
    IsLimitShape ν K ↔ ∃ μ : AdmissibleLaw, μ.val = ν ∧ limitShape μ = K := by
  unfold IsLimitShape
  rw [admissible_iff]
  simp only [convergesTo_iff]
  constructor
  · rintro ⟨h, hK, ha⟩
    exact ⟨⟨ν, h⟩, rfl, (ProofAtlas.FPP.Lattice.normalized_limit.shape_iff ⟨ν, h⟩ hK).mp ha⟩
  · rintro ⟨μ, rfl, rfl⟩
    exact ⟨μ.property, ProofAtlas.FPP.Lattice.limitShape_compact μ,
      ProofAtlas.FPP.Lattice.ae_limitShape μ⟩

theorem isLimitShape_limitShape (μ : AdmissibleLaw) : IsLimitShape μ.val (limitShape μ) :=
  (isLimitShape_iff _ _).mpr ⟨μ, rfl, rfl⟩

theorem momentScales_eq (K : Set Plane) :
    momentScales K = ProofAtlas.FPP.Lattice.realizingMoments K := by
  ext m
  constructor
  · rintro ⟨ν, h, rfl⟩
    obtain ⟨μ, rfl, hμ⟩ := (isLimitShape_iff ν K).mp h
    exact ⟨μ, hμ, Real.coe_sqrt⟩
  · rintro ⟨μ, rfl, rfl⟩
    exact ⟨μ.val, isLimitShape_limitShape μ, Real.coe_sqrt.symm⟩

/-! ### The tests -/

variable {n : ℕ}

theorem search_eq (d : ℕ) (V : Finset Vertex) (x y : Vertex) :
    search d V x y = ProofAtlas.FPP.Lattice.search d V x y := by
  induction d generalizing V y with
  | zero => rfl
  | succ d ih =>
    unfold search ProofAtlas.FPP.Lattice.search
    simp only [ih]
    rfl

theorem paths_eq : paths = ProofAtlas.FPP.Lattice.paths := by
  funext V x y
  exact search_eq _ _ _ _

theorem boxTime_eq : boxTime = ProofAtlas.FPP.Lattice.Rounding.pathMinimum := by
  funext b z cost
  unfold boxTime
  rw [paths_eq]
  rfl

theorem upper_eq (c : Counts n) : upper c = ProofAtlas.FPP.Lattice.Rounding.upperRat c := by
  have h : upperCandidate c = ProofAtlas.FPP.Lattice.Rounding.exactCandidate c := by
    funext p g
    unfold upperCandidate
    rw [boxTime_eq]
    rfl
  funext p
  unfold upper
  simp only [h]
  rfl

theorem fastCrossing_eq : fastCrossing = ProofAtlas.FPP.Lattice.LowerSearch.bad := by
  funext q j H l w
  unfold fastCrossing
  rw [paths_eq]
  rfl

theorem fastProbability_eq (c : Counts n) :
    fastProbability c = ProofAtlas.FPP.Lattice.LowerSearch.fastProbability c := by
  funext q j H l
  unfold fastProbability
  rw [fastCrossing_eq]
  rfl

theorem lower_eq (c : Counts n) : lower c = ProofAtlas.FPP.Lattice.LowerSearch.entry c := by
  have hp : passes c = ProofAtlas.FPP.Lattice.LowerSearch.passes c := by
    funext q
    unfold passes
    rw [fastProbability_eq]
    rfl
  have h : certified c = ProofAtlas.FPP.Lattice.LowerSearch.certified c := by
    unfold certified
    rw [hp]
    rfl
  funext p
  unfold lower
  simp only [h]
  rfl

theorem testForm_eq (c : Counts n) (t) :
    testForm c t = ProofAtlas.FPP.vector (n : ℚ)
      (ProofAtlas.FPP.Lattice.LowerSearch.entry c)
      (ProofAtlas.FPP.Lattice.Rounding.upperRat c) t := by
  have hs (i : Bool × Grid n) : slope c i = ProofAtlas.FPP.slope (n : ℚ)
      (ProofAtlas.FPP.Lattice.LowerSearch.entry c)
      (ProofAtlas.FPP.Lattice.Rounding.upperRat c) i := by
    rw [slope, upper_eq, lower_eq]
    rfl
  rcases t with _ | ⟨i, _ | j⟩
  · rfl
  · simp only [testForm, hs]
    rfl
  · simp only [testForm, hs, ProofAtlas.FPP.vector, ProofAtlas.FPP.pair]
    split_ifs
    · rfl
    · funext v
      simp [ProofAtlas.FPP.spike]

theorem evaluate_eq (K : Set Plane) (k : ℕ) (z : Grid (k + 1) → ℚ) :
    evaluate K z = ProofAtlas.FPP.Lattice.radialSum K k z := rfl

theorem test_eq (K : Set Plane) : test K = ProofAtlas.FPP.Lattice.test K := by
  funext k
  have : Nonempty (levelLaws (k + 1)) :=
    (ProofAtlas.FPP.Lattice.enumerate_nonempty k).to_subtype
  unfold test ProofAtlas.FPP.Lattice.test
  rw [← Finset.inf'_univ_eq_ciInf]
  refine eq_of_forall_ge_iff fun b => ?_
  rw [Finset.inf'_le_iff, Finset.inf'_le_iff]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨⟨ProofAtlas.FPP.Lattice.vectors c.val, Finset.mem_image_of_mem _ c.property⟩,
      Finset.mem_attach _ _, Finset.sup'_le _ _ fun z hz => ?_⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    rw [← testForm_eq, ← evaluate_eq]
    exact (le_ciSup (Finite.bddAbove_range fun t => evaluate K (testForm c.val t)) t).trans h
  · rintro ⟨⟨F, hF⟩, _, h⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    refine ⟨⟨c, hc⟩, Finset.mem_univ _, ciSup_le fun t => ?_⟩
    rw [evaluate_eq, testForm_eq]
    exact (Finset.sup'_le_iff _ _).mp h _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

/-! ### Prescribed radii -/

theorem atMostPoints_iff (ν : ProbabilityMeasure ℝ≥0) (k : ℕ) :
    AtMostPoints ν k ↔ ProofAtlas.FPP.Lattice.FewAtoms ν k := Iff.rfl

theorem realizes_iff {d : ℕ} (ν : ProbabilityMeasure ℝ≥0) (S y : Fin d → ℝ) :
    Realizes ν S y ↔ ∃ μ : AdmissibleLaw, μ.val = ν ∧
      ∀ i, gauge (limitShape μ) (ProofAtlas.FPP.Lattice.diamondPoint (S i)) = y i := by
  constructor
  · rintro ⟨K, hK, hy⟩
    obtain ⟨μ, rfl, rfl⟩ := (isLimitShape_iff ν K).mp hK
    exact ⟨μ, rfl, hy⟩
  · rintro ⟨μ, rfl, hy⟩
    exact ⟨_, isLimitShape_limitShape μ, hy⟩

theorem radialData_eq {d : ℕ} (k : ℕ) (S : Fin d → ℝ) :
    radialData k S = ProofAtlas.FPP.Lattice.radialData k S := by
  ext y
  constructor
  · rintro ⟨ν, hν, h⟩
    obtain ⟨μ, rfl, hy⟩ := (realizes_iff ν S y).mp h
    exact ⟨μ, hν, funext fun i => (hy i).symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ.val, hμ, (realizes_iff _ _ _).mpr ⟨μ, rfl, fun _ => rfl⟩⟩

/-! ### The eight theorems -/

theorem existsUnique {ν : ProbabilityMeasure ℝ≥0} (hν : Admissible ν) :
    ∃ K, IsLimitShape ν K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ ∀ K', IsLimitShape ν K' → K' = K := by
  let μ : AdmissibleLaw := ⟨ν, (admissible_iff ν).mp hν⟩
  refine ⟨limitShape μ, isLimitShape_limitShape μ, ProofAtlas.FPP.Lattice.limitShape_convex μ,
    ProofAtlas.FPP.Lattice.zero_interior_limitShape μ, fun K' h => ?_⟩
  obtain ⟨μ', hμ, rfl⟩ := (isLimitShape_iff ν K').mp h
  rw [show μ' = μ from Subtype.ext hμ]

theorem criterion {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν, IsLimitShape ν K) ↔ 0 ∈ interior K ∧ BddAbove (range (test K)) := by
  rw [test_eq, ← ProofAtlas.FPP.Lattice.generated_criterion hK hc]
  simp only [isLimitShape_iff]
  exact ⟨fun ⟨_, μ, _, h⟩ => ⟨μ, h⟩, fun ⟨μ, h⟩ => ⟨_, μ, rfl, h⟩⟩

theorem moment {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : 0 ∈ interior K) :
    (BddAbove (range (test K)) → IsLeast (momentScales K) (⨆ k, test K k) ∧
      Tendsto (test K) atTop (𝓝 (⨆ k, test K k))) ∧
    (¬BddAbove (range (test K)) → momentScales K = ∅ ∧ Tendsto (test K) atTop atTop) := by
  have h := ProofAtlas.FPP.Lattice.optimal_moment hK hc h0
  rw [ProofAtlas.FPP.Lattice.shapeMoments_eq hK, ← momentScales_eq, ← test_eq] at h
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨_, hl, _, ht⟩ | ⟨hn, _⟩ := h
    · exact ⟨hl, ht⟩
    · exact absurd hb hn
  · obtain ⟨hn, _⟩ | ⟨_, he⟩ := h
    · exact absurd hn hb
    · exact he

theorem sparse (c : Counts n) (t) :
    (Finset.univ.filter fun v => testForm c t v ≠ 0).card ≤ 2 := by
  rw [testForm_eq]
  exact ProofAtlas.FPP.forms_sparse (Finset.mem_image_of_mem _ (Finset.mem_univ t))

theorem dimension {d k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) :
    dimH (radialData k S) = min (d : ℝ≥0∞) ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
  rw [radialData_eq]
  exact ProofAtlas.FPP.Lattice.dimH_radialData hk hS hi

theorem independent {d k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) (hd : d ≤ 2 * k - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ ∀ y ∈ Icc a b,
      (∃ ν, AtMostPoints ν k ∧ (∀ᵐ t : ℝ≥0 ∂(ν : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
        Realizes ν S y) ∧
      ∃ ν, HasSmoothDensity ν ε ∧ Realizes ν S y := by
  lift ε to ℝ≥0 using hε.le
  obtain ⟨a, b, hab, h⟩ :=
    ProofAtlas.FPP.Lattice.radial_box hk hS hi hd (NNReal.coe_pos.mp hε)
  refine ⟨a, b, hab, fun y hy => ?_⟩
  obtain ⟨⟨μ, hk, hs, hy₁⟩, ρ, hd, hy₂⟩ := h y hy
  refine ⟨⟨μ.val, hk, hs.mono fun t ht => ?_, (realizes_iff _ _ _).mpr ⟨μ, rfl, hy₁⟩⟩,
    ρ.val, ?_, (realizes_iff _ _ _).mpr ⟨ρ, rfl, hy₂⟩⟩
  · exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  · obtain ⟨g, hg, h0, hs, hm⟩ := hd
    exact ⟨g, hg, h0, by simpa using hs, hm⟩

theorem interpolation {s : ℕ → ℝ} {r ε : ℝ} (hs : s 0 ≤ 1) (ha : StrictAnti s)
    (hr : Tendsto s atTop (𝓝 r)) (h0 : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1 + ε) ∧
      ∃ (ν : (∀ j, Icc (lo j) (hi j)) → ProbabilityMeasure ℝ≥0)
        (K : (∀ j, Icc (lo j) (hi j)) → NonemptyCompacts Plane),
        Continuous ν ∧ IsClosedEmbedding K ∧ ∀ y, IsLimitShape (ν y) (K y) ∧
          (∀ᵐ t : ℝ≥0 ∂(ν y : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
          (∀ j, gauge (K y : Set Plane) (sectorPoint (s j)) = y j) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, gauge (K y : Set Plane) (sectorPoint t) = 1 ↔ t ≤ r := by
  obtain ⟨lo, hi, hI, ν, hν, hsupp, hval, hone, hK, _⟩ :=
    ProofAtlas.FPP.Interpolation.infinite_interpolation hs ha hr h0 hε
  refine ⟨lo, hi, hI, fun y => (ν y).val,
    fun y => ProofAtlas.FPP.Lattice.compactShape (ν y),
    continuous_subtype_val.comp hν, hK, fun y => ⟨isLimitShape_limitShape (ν y), hsupp y, ?_, ?_⟩⟩
  · intro j
    exact (ProofAtlas.FPP.Lattice.gauge_limitShape _ _).trans (hval y j)
  · intro t ht
    rw [← hone y t ht, ← ProofAtlas.FPP.Lattice.gauge_limitShape]
    rfl

theorem infinitelyMany :
    ∃ (ν : ProbabilityMeasure ℝ≥0) (K : Set Plane), IsLimitShape ν K ∧
      (∀ᵐ t ∂(ν : Measure ℝ≥0), t ∈ Icc (1 : ℝ≥0) 2 ∧ ∃ q : ℚ, (q : ℝ) = t) ∧
      ∀ (μ : ProbabilityMeasure ℝ≥0) (k : ℕ), AtMostPoints μ k →
        ∀ᵐ w ∂environment μ, ¬ConvergesTo w K := by
  refine ⟨ProofAtlas.FPP.Exclusion.law.val, ProofAtlas.FPP.Exclusion.body,
    isLimitShape_limitShape _, ProofAtlas.FPP.Exclusion.law_rational, fun μ k h => ?_⟩
  simp only [convergesTo_iff]
  exact ProofAtlas.FPP.Exclusion.all_finite_fail μ k h

end FirstPassageShapes

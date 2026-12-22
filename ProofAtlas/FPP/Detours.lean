module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Subadditive

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace ProofAtlas.FPP

/-! ## Four samples and detours, Section 2 of *Radial tests and interpolation*

Times are finite nonnegative reals. Integrals of squares are extended nonnegative
reals throughout, so a single edge may have infinite mean.
-/

/-- Minimum of four times, arranged in pairs. -/
def minFour (t : Fin 4 → ℝ≥0) : ℝ≥0 :=
  min (min (t 0) (t 1)) (min (t 2) (t 3))

theorem lt_minFour_iff {t : Fin 4 → ℝ≥0} {s : ℝ≥0} :
    s < minFour t ↔ ∀ i, s < t i := by
  simp [minFour, lt_min_iff, Fin.forall_fin_succ, and_assoc]

theorem minFour_le (t : Fin 4 → ℝ≥0) (i : Fin 4) : minFour t ≤ t i :=
  le_of_not_gt fun h ↦ (lt_irrefl _) (lt_minFour_iff.mp h i)

theorem le_minFour_iff {t : Fin 4 → ℝ≥0} {s : ℝ≥0} :
    s ≤ minFour t ↔ ∀ i, s ≤ t i := by
  simp [minFour, Fin.forall_fin_succ, and_assoc]

@[fun_prop] theorem continuous_minFour : Continuous minFour := by
  unfold minFour
  fun_prop

/-- Distribution of four independent edge weights. -/
def fourSamples (ν : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure (Fin 4 → ℝ≥0) :=
  ProbabilityMeasure.pi (fun _ : Fin 4 ↦ ν)

@[fun_prop] theorem continuous_fourSamples : Continuous fourSamples := by
  unfold fourSamples
  fun_prop

/-- Squared normalization scale, allowing infinity. -/
def momentSq (ν : ProbabilityMeasure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ t, ↑(minFour t ^ 2) ∂(fourSamples ν : Measure (Fin 4 → ℝ≥0))

/-- The normalized class D includes laws with an atom at zero of any size. -/
def normalizedLaws : Set (ProbabilityMeasure ℝ≥0) := {ν | momentSq ν ≤ 1}

/-- The equality in (2.3), with no restrictions on atoms or moments. -/
theorem fourSamples_tail (ν : ProbabilityMeasure ℝ≥0) (s : ℝ≥0) :
    fourSamples ν {t | s < minFour t} = ν (Ioi s) ^ 4 := by
  have h : {t : Fin 4 → ℝ≥0 | s < minFour t} =
      Set.pi univ (fun _ : Fin 4 ↦ Ioi s) := by
    ext
    simp [Set.mem_pi, lt_minFour_iff]
  simp [h, fourSamples]

/-- Markov's inequality for the unnormalized four-sample moment. -/
theorem tail_mul_le_momentSq (ν : ProbabilityMeasure ℝ≥0) (s : ℝ≥0) :
    ↑(s ^ 2 * ν (Ioi s) ^ 4) ≤ momentSq ν := by
  rw [← fourSamples_tail, ENNReal.coe_mul,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have hf : Measurable (fun t ↦ (↑(minFour t ^ 2) : ℝ≥0∞)) := by fun_prop
  refine le_trans ?_ (mul_meas_ge_le_lintegral hf ↑(s ^ 2))
  refine mul_le_mul_right (measure_mono ?_) _
  intro t ht
  exact ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ (show (0 : ℝ≥0) ≤ s from zero_le) (le_of_lt ht) 2)

/-- The upper bound of (2.3), equivalently written without division or roots. -/
theorem normalized_tail {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws) (s : ℝ≥0) :
    s * ν (Ioi s) ^ 2 ≤ 1 := by
  refine (sq_le_sq₀ zero_le zero_le).mp ?_
  rw [mul_pow, ← pow_mul, one_pow]
  exact ENNReal.coe_le_coe.mp ((tail_mul_le_momentSq ν s).trans hν)

/-- Probability lost above the cap in Lemma 2.1. -/
theorem normalized_cap_tail {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws)
    {n : ℕ} (hn : 0 < n) :
    ν (Ioi (n ^ 4 : ℝ≥0)) ≤ 1 / (n : ℝ≥0) ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (sq_le_sq₀ zero_le zero_le).mp ?_
  rw [mul_pow, ← pow_mul, one_pow]
  exact normalized_tail hν _

theorem normalizedLaws_tight :
    IsTightMeasureSet {(ν : Measure ℝ≥0) | ν ∈ normalizedLaws} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hδ' : 0 < δ := ENNReal.coe_pos.mp hδ
  refine ⟨Icc 0 (δ ^ 2)⁻¹, isCompact_Icc, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have heq : (Icc 0 (δ ^ 2)⁻¹)ᶜ = Ioi (δ ^ 2)⁻¹ := by
    ext
    simp
  rw [heq, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply le_trans _ hδε.le
  rw [ENNReal.coe_le_coe, ← sq_le_sq₀ zero_le zero_le]
  simpa using (inv_mul_le_iff₀ (pow_pos hδ' 2)).mp (normalized_tail hν (δ ^ 2)⁻¹)


/-- Truncated square, as a bounded continuous test of a product distribution. -/
def minFourTrunc (n : ℕ) : (Fin 4 → ℝ≥0) →ᵇ ℝ≥0 where
  toFun t := min (minFour t ^ 2) n
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨n, fun x y ↦ ?_⟩
    rw [NNReal.dist_eq, abs_le]
    have hb (t : Fin 4 → ℝ≥0) : (↑(min (minFour t ^ 2) (n : ℝ≥0)) : ℝ) ≤ n := by
      exact_mod_cast min_le_right (minFour t ^ (2 : ℕ)) (n : ℝ≥0)
    exact ⟨neg_le_sub_iff_le_add.mpr ((hb y).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))),
      sub_le_self _ (NNReal.coe_nonneg _) |>.trans (hb x)⟩

/-- Monotone convergence keeps the moment constraint at a weak limit. -/
theorem momentSq_eq_iSup (ν : ProbabilityMeasure ℝ≥0) :
    momentSq ν = ⨆ n, ∫⁻ t, ↑(minFourTrunc n t)
        ∂(fourSamples ν : Measure (Fin 4 → ℝ≥0)) := by
  have hm : Monotone (fun n t ↦ (↑(minFourTrunc n t) : ℝ≥0∞)) :=
    fun _ _ h _ ↦ ENNReal.coe_le_coe.mpr (min_le_min_left _ (Nat.cast_le.mpr h))
  rw [← lintegral_iSup (fun n ↦ by fun_prop) hm]
  apply lintegral_congr
  intro t
  change (↑(minFour t ^ 2) : ℝ≥0∞) = ⨆ n : ℕ, ↑(min (minFour t ^ 2) (n : ℝ≥0))
  refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.coe_le_coe.mpr (min_le_left _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge (minFour t ^ 2)
  exact le_iSup_of_le n (by rw [min_eq_left hn])

theorem normalizedLaws_closed : IsClosed normalizedLaws := by
  let f (n : ℕ) (ν : ProbabilityMeasure ℝ≥0) : ℝ≥0∞ :=
    ∫⁻ t, ↑(minFourTrunc n t) ∂(fourSamples ν : Measure (Fin 4 → ℝ≥0))
  have hf (n : ℕ) : Continuous (f n) :=
    (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
      (minFourTrunc n)).comp continuous_fourSamples
  have heq : normalizedLaws = ⋂ n : ℕ, (f n) ⁻¹' Iic 1 := by
    ext ν
    simp [normalizedLaws, momentSq_eq_iSup, f]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_Iic.preimage (hf n)

/-- Compactness of D in the weak topology of Borel probability measures. -/
theorem normalizedLaws_compact : IsCompact normalizedLaws := by
  simpa only [normalizedLaws_closed.closure_eq] using
    isCompact_closure_of_isTightMeasureSet (S := normalizedLaws) normalizedLaws_tight


/-! ## One step via four edge-disjoint detours

The edge set need not be finite. Only the four local routes must be finite.
-/

variable {E Ω : Type*}

/-- Four nonempty disjoint sets of at most nine edges each. -/
structure FourRoutes (E : Type*) where
  edges : Fin 4 → Finset E
  nonempty : ∀ i, (edges i).Nonempty
  short : ∀ i, (edges i).card ≤ 9
  separate : Pairwise (fun i j ↦ Disjoint (edges i) (edges j))

namespace FourRoutes

variable (R : FourRoutes E)

/-- All ways of marking one edge on each route. -/
abbrev Marks := (i : Fin 4) → ↥(R.edges i)

theorem card_marks_le : Fintype.card R.Marks ≤ 9 ^ 4 := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : Fin 4, (9 : ℕ) := Finset.prod_le_prod fun i _ ↦ by
      rw [Fintype.card_coe]
      exact R.short i
    _ = 9 ^ 4 := by simp

theorem marks_injective (a : R.Marks) : Function.Injective (fun i ↦ (a i).val) := by
  intro i j h
  by_contra hij
  apply Finset.disjoint_left.mp (R.separate hij) (a i).property
  change (a i).val = (a j).val at h
  rw [h]
  exact (a j).property

/-- Minimum of the four crossing times. -/
def cost (w : E → ℝ≥0) : ℝ≥0 :=
  minFour fun i ↦ ∑ e ∈ R.edges i, w e

theorem cost_le (w : E → ℝ≥0) (i : Fin 4) : R.cost w ≤ ∑ e ∈ R.edges i, w e :=
  minFour_le _ i

/-- Marking a maximal edge on each route gives a pointwise bound. -/
theorem cost_le_nine_mul (w : E → ℝ≥0) :
    ∃ a : R.Marks, R.cost w ≤ 9 * minFour (fun i ↦ w (a i)) := by
  have h (i : Fin 4) : ∃ e : ↥(R.edges i), ∀ e' ∈ R.edges i, w e' ≤ w e := by
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (R.edges i) w (R.nonempty i)
    exact ⟨⟨e, he⟩, hmax⟩
  choose a ha using h
  refine ⟨a, ?_⟩
  rw [mul_comm, ← div_le_iff₀ (by positivity), le_minFour_iff]
  intro i
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine le_trans (R.cost_le w i) ?_
  have hle := Finset.sum_le_card_nsmul (R.edges i) w (w (a i)) (ha i)
  rw [nsmul_eq_mul] at hle
  exact hle.trans (mul_le_mul_left (by exact_mod_cast R.short i) _)

variable [MeasurableSpace Ω] {P : Measure Ω} {ν : ProbabilityMeasure ℝ≥0}
    {X : E → Ω → ℝ≥0}

/-- Joint law for a fixed marking. The random maximizing marking itself need
not have this product law. -/
theorem marks_law (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P)
    (a : R.Marks) :
    HasLaw (fun ω i ↦ X (a i) ω) (fourSamples ν) P :=
  (hind.precomp (R.marks_injective a)).hasLaw_pi
    (μ := fun _ ↦ ν.toMeasure) (fun i ↦ hX (a i))

/-- Detour probability estimate in the proof of (2.4), at threshold 9s. -/
theorem cost_tail (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P) (s : ℝ≥0) :
    P {ω | 9 * s < R.cost (fun e ↦ X e ω)} ≤
      9 ^ 4 * (ν.toMeasure (Ioi s)) ^ 4 := by
  let bad (a : R.Marks) := {ω | s < minFour (fun i ↦ X (a i) ω)}
  have hsub : {ω | 9 * s < R.cost (fun e ↦ X e ω)} ⊆ ⋃ a, bad a := by
    intro ω h
    obtain ⟨a, ha⟩ := R.cost_le_nine_mul (fun e ↦ X e ω)
    exact mem_iUnion.mpr ⟨a, lt_of_mul_lt_mul_left (lt_of_lt_of_le h ha) (show (0 : ℝ≥0) ≤ 9 from zero_le)⟩
  have hbad (a : R.Marks) : P (bad a) = ν.toMeasure (Ioi s) ^ 4 := by
    rw [(R.marks_law hX hind a).measure_eq
        (p := fun t ↦ s < minFour t) (measurableSet_lt measurable_const continuous_minFour.measurable),
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, fourSamples_tail,
      ENNReal.coe_pow, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P bad)).trans ?_
  simp_rw [hbad]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast R.card_marks_le) _


/-- The one-step L² estimate of (2.4). Sum over the fixed choices of one
edge per route before integrating. This avoids any moment hypothesis on one
individual edge and also covers a non-normalized law. -/
theorem cost_secondMoment (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P) :
    (∫⁻ ω, ↑(R.cost (fun e ↦ X e ω) ^ 2) ∂P) ≤ (9 ^ 3) ^ 2 * momentSq ν := by
  let f (t : Fin 4 → ℝ≥0) : ℝ≥0∞ := ↑(minFour t ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  let g (a : R.Marks) (ω : Ω) := f (fun i ↦ X (a i) ω)
  have hg (a : R.Marks) : AEMeasurable (g a) P :=
    hf.comp_aemeasurable (R.marks_law hX hind a).aemeasurable
  have hint (a : R.Marks) : (∫⁻ ω, g a ω ∂P) = momentSq ν :=
    (R.marks_law hX hind a).lintegral_comp hf.aemeasurable
  calc
    _ ≤ ∫⁻ ω, 9 ^ 2 * ∑ a, g a ω ∂P := by
      apply lintegral_mono
      intro ω
      obtain ⟨a, ha⟩ := R.cost_le_nine_mul (fun e ↦ X e ω)
      refine (ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ zero_le ha 2)).trans ?_
      rw [mul_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      rw [show ((9 : ℝ≥0) : ℝ≥0∞) = 9 by norm_num]
      exact mul_le_mul_right (Finset.single_le_sum (f := fun b ↦ g b ω)
        (fun _ _ ↦ zero_le) (Finset.mem_univ a)) _
    _ = 9 ^ 2 * (↑(Fintype.card R.Marks) * momentSq ν) := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum' _ (fun a _ ↦ hg a)]
      simp_rw [hint]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 9 ^ 2 * (9 ^ 4 * momentSq ν) :=
      mul_le_mul_right (mul_le_mul_left (by exact_mod_cast R.card_marks_le) _) _
    _ = _ := by rw [← mul_assoc, ← pow_add, ← pow_mul]

theorem cost_secondMoment_normalized (hν : ν ∈ normalizedLaws)
    (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P) :
    (∫⁻ ω, ↑(R.cost (fun e ↦ X e ω) ^ 2) ∂P) ≤ (9 ^ 3) ^ 2 := by
  simpa only [mul_one] using
    (R.cost_secondMoment hX hind).trans (mul_le_mul_right (show momentSq ν ≤ 1 from hν) _)

end FourRoutes


namespace FourRoutes

variable [MeasurableSpace Ω] {P : Measure Ω} {ν : ProbabilityMeasure ℝ≥0}
    {X : E → Ω → ℝ≥0} (R : FourRoutes E)

/-- Sum of the cheapest local routes after an arbitrary list of embeddings. -/
def chainCost (l : List (E ↪ E)) (w : E → ℝ≥0) : ℝ≥0 :=
  (l.map (fun f : E ↪ E ↦ R.cost (w ∘ f))).sum

theorem chainCost_eq_sum (l : List (E ↪ E)) (w : E → ℝ≥0) :
    R.chainCost l w = ∑ i : Fin l.length, R.cost (w ∘ l.get i) := by
  rw [← List.sum_ofFn]
  unfold chainCost
  conv => lhs; arg 1; arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

theorem cost_aemeasurable (hX : ∀ e, AEMeasurable (X e) P) :
    AEMeasurable (fun ω ↦ R.cost (fun e ↦ X e ω)) P := by
  apply continuous_minFour.measurable.comp_aemeasurable
  exact aemeasurable_pi_iff.mpr fun i ↦
    Finset.aemeasurable_fun_sum _ (fun e _ ↦ hX e)

/-- Cauchy-Schwarz along a chain. No independence between steps is used. -/
theorem chainCost_secondMoment (hν : ν ∈ normalizedLaws)
    (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P) (l : List (E ↪ E)) :
    (∫⁻ ω, ↑(R.chainCost l (fun e ↦ X e ω) ^ 2) ∂P) ≤ (↑l.length * 9 ^ 3) ^ 2 := by
  let g (i : Fin l.length) (ω : Ω) := R.cost (fun e ↦ X (l.get i e) ω)
  let q (i : Fin l.length) (ω : Ω) := (↑(g i ω ^ 2) : ℝ≥0∞)
  have hq (i : Fin l.length) : AEMeasurable (q i) P := by
    have hg : AEMeasurable (g i) P :=
      R.cost_aemeasurable (X := fun e ↦ X (l.get i e)) (fun e ↦ (hX _).aemeasurable)
    exact (hg.pow_const 2).coe_nnreal_ennreal
  have hle (i : Fin l.length) : (∫⁻ ω, q i ω ∂P) ≤ (9 ^ 3) ^ 2 :=
    R.cost_secondMoment_normalized hν (fun e ↦ hX (l.get i e)) (hind.precomp (l.get i).injective)
  calc
    _ ≤ ∫⁻ ω, ↑l.length * ∑ i, q i ω ∂P := by
      apply lintegral_mono
      intro ω
      have h : (∑ i, g i ω) ^ 2 ≤ (l.length : ℝ≥0) * ∑ i, g i ω ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ≥0)) (fun i ↦ g i ω)
      have h' := ENNReal.coe_le_coe.mpr h
      rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.ofNNReal_finsetSum] at h'
      simp only [chainCost_eq_sum]
      exact h'
    _ = ↑l.length * ∑ i, ∫⁻ ω, q i ω ∂P := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' _ (fun i _ ↦ hq i)]
    _ ≤ ↑l.length * ∑ _ : Fin l.length, (9 ^ 3) ^ 2 :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hle i) _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_pow, sq (l.length : ℝ≥0∞)]

end FourRoutes


/-! ## Geometry of the planar box -/

namespace Lattice

abbrev Vertex := ℤ × ℤ

/-- Symmetric weights. Only adjacent pairs enter a passage time. -/
abbrev Bond := Sym2 Vertex

def radius (x : Vertex) : ℕ := max x.1.natAbs x.2.natAbs

def taxicab (x y : Vertex) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- A finite nearest-neighbour walk inside the box, with its exact cost.
The concatenation rule permits arbitrary repeats. -/
inductive Trip (b : ℕ) (w : Bond → ℝ≥0) : Vertex → Vertex → ℝ≥0 → Prop
  | stay {x} (hx : radius x ≤ b) : Trip b w x x 0
  | step {x y} (hx : radius x ≤ b) (hy : radius y ≤ b) (h : taxicab x y = 1) :
      Trip b w x y (w s(x, y))
  | append {x y z c d} (h₁ : Trip b w x y c) (h₂ : Trip b w y z d) :
      Trip b w x z (c + d)

/-- Passage time from the origin in the induced box of radius b.
We use this only when the destination is reachable. -/
def boxTime (b : ℕ) (z : Vertex) (w : Bond → ℝ≥0) : ℝ≥0 :=
  sInf {c | Trip b w 0 z c}

/-- Vertex lists omit the starting vertex. -/
def traversed : Vertex → List Vertex → List Bond
  | _, [] => []
  | x, y :: l => s(x,y) :: traversed y l

def valid (b : ℕ) (z : Vertex) : Vertex → List Vertex → Bool
  | x, [] => decide (radius x ≤ b ∧ x = z)
  | x, y :: l => decide (radius x ≤ b ∧ taxicab x y = 1) && valid b z y l

def east : Vertex := (1, 0)

/-- The direct step, upper and lower squares, and exterior detour. -/
def detour (i : Fin 4) : List Vertex :=
  if i = 0 then [east] else
  if i = 1 then [(0, 1), (1, 1), east] else
  if i = 2 then [(0, -1), (1, -1), east] else
    [(-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), east]

theorem detour_valid : ∀ i, valid 2 east 0 (detour i) = true := by decide

theorem detour_nodup : ∀ i, (traversed 0 (detour i)).Nodup := by decide

def eastRoutes : FourRoutes Bond where
  edges i := (traversed 0 (detour i)).toFinset
  nonempty := by decide
  short := by decide
  separate := by
    unfold Pairwise
    decide

theorem valid_trip {x z : Vertex} {b : ℕ} {l : List Vertex} (w : Bond → ℝ≥0)
    (h : valid b z x l = true) : Trip b w x z ((traversed x l).map w).sum := by
  induction l generalizing x with
  | nil =>
    simp [valid] at h
    rw [h.2]
    exact Trip.stay (h.2 ▸ h.1)
  | cons y l ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hy : radius y ≤ b := by
      have h' := h.2
      cases l <;> simp [valid] at h' <;> tauto
    exact (Trip.step h.1.1 hy h.1.2).append (ih h.2)

theorem eastRoutes_realized (w : Bond → ℝ≥0) :
    Trip 2 w 0 east (eastRoutes.cost w) := by
  have hmin (t : Fin 4 → ℝ≥0) : ∃ i, minFour t = t i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
    exact ⟨i, le_antisymm (minFour_le t i) (le_minFour_iff.mpr fun j ↦ hi j (Finset.mem_univ _))⟩
  obtain ⟨i, hi⟩ := hmin (fun i ↦ ∑ e ∈ eastRoutes.edges i, w e)
  unfold FourRoutes.cost
  rw [hi]
  change Trip 2 w 0 east (∑ e ∈ (traversed 0 (detour i)).toFinset, w e)
  rw [List.sum_toFinset w (detour_nodup i)]
  exact valid_trip w (detour_valid i)


/-- A translated, possibly reflected and swapped coordinate system. -/
def frame (u : Vertex) (swap neg : Bool) : Vertex ↪ Vertex where
  toFun x :=
    let t := if neg then -x.1 else x.1
    if swap then (u.1 + x.2, u.2 + t) else (u.1 + t, u.2 + x.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases swap <;> cases neg <;> simp <;> omega

def reindex (f : Vertex ↪ Vertex) : Bond ↪ Bond :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

theorem frame_zero (u : Vertex) (swap neg : Bool) : frame u swap neg 0 = u := by
  cases swap <;> cases neg <;> simp [frame]

theorem frame_radius (u x : Vertex) (swap neg : Bool) :
    radius (frame u swap neg x) ≤ radius u + radius x := by
  cases swap <;> cases neg <;> simp [radius, frame] <;> omega

theorem frame_taxicab (u x y : Vertex) (swap neg : Bool) :
    taxicab (frame u swap neg x) (frame u swap neg y) = taxicab x y := by
  cases swap <;> cases neg <;> simp [taxicab, frame] <;> omega

theorem trip_reindex {a b : ℕ} {w : Bond → ℝ≥0} {x y : Vertex} {c : ℝ≥0}
    {f : Vertex ↪ Vertex} (hbox : ∀ z, radius z ≤ a → radius (f z) ≤ b)
    (hd : ∀ p q, taxicab (f p) (f q) = taxicab p q)
    (h : Trip a (w ∘ reindex f) x y c) : Trip b w (f x) (f y) c := by
  induction h with
  | stay hx => exact Trip.stay (hbox _ hx)
  | step hx hy hxy => exact Trip.step (hbox _ hx) (hbox _ hy) ((hd _ _).trans hxy)
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂

/-- Local detours based at u fit in the two-site enlargement. -/
theorem frame_trip {u : Vertex} {b : ℕ} (hu : radius u + 2 ≤ b) (swap neg : Bool)
    (w : Bond → ℝ≥0) :
    Trip b w u (frame u swap neg east)
      (eastRoutes.cost (w ∘ reindex (frame u swap neg))) := by
  have hbox (z : Vertex) (hz : radius z ≤ 2) : radius (frame u swap neg z) ≤ b :=
    (frame_radius _ _ _ _).trans ((Nat.add_le_add_left hz _).trans hu)
  simpa only [frame_zero] using
    trip_reindex (w := w) hbox (fun p q ↦ frame_taxicab u p q swap neg)
      (eastRoutes_realized _)

/-- One step toward the origin along a nonzero coordinate. -/
theorem predecessor {z : Vertex} (hz : z ≠ 0) :
    ∃ (u : Vertex) (swap neg : Bool), radius u ≤ radius z ∧
      taxicab 0 u + 1 = taxicab 0 z ∧ frame u swap neg east = z := by
  obtain ⟨a,b⟩ := z
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    exact hz (Prod.ext hn.1 hn.2)
  rcases h with ha | hb
  · rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact ⟨(a + 1, b), false, true, by simp [radius, taxicab, frame, east]; omega⟩
    · exact ⟨(a - 1, b), false, false, by simp [radius, taxicab, frame, east]; omega⟩
  · rcases lt_or_gt_of_ne hb with hneg | hpos
    · exact ⟨(a, b + 1), true, true, by simp [radius, taxicab, frame, east]; omega⟩
    · exact ⟨(a, b - 1), true, false, by simp [radius, taxicab, frame, east]; omega⟩


/-- A fixed chain of coordinate steps whose cheapest detours always
concatenate to an actual walk inside the box. -/
theorem detour_chain (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    ∃ l : List (Bond ↪ Bond), l.length = taxicab 0 z ∧
      ∀ w, Trip b w 0 z (eastRoutes.chainCost l w) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨[], by simp [taxicab], fun _ ↦ Trip.stay (by omega)⟩
  obtain ⟨u, swap, neg, hu, hdist, hstep⟩ := predecessor hz
  have hub : radius u + 2 ≤ b := by omega
  obtain ⟨l, hl, ht⟩ := detour_chain u hub
  refine ⟨l ++ [reindex (frame u swap neg)], by simp [hl, hdist], ?_⟩
  intro w
  have h := (ht w).append (frame_trip hub swap neg w)
  rw [hstep] at h
  simpa [FourRoutes.chainCost] using h
termination_by taxicab 0 z
decreasing_by omega

/-- The finite-box second moment bound (2.4). No finite first moment of a
single edge and no restriction on the mass at zero are needed. -/
theorem boxTime_secondMoment [MeasurableSpace Ω] {P : Measure Ω}
    {ν : ProbabilityMeasure ℝ≥0} {X : Bond → Ω → ℝ≥0}
    (hν : ν ∈ normalizedLaws) (hX : ∀ e, HasLaw (X e) ν P) (hind : iIndepFun X P)
    (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    (∫⁻ ω, ↑(boxTime b z (fun e ↦ X e ω) ^ 2) ∂P) ≤ (1458 * ↑(radius z)) ^ 2 := by
  obtain ⟨l, hl, ht⟩ := detour_chain z hb
  refine le_trans ?_ (le_trans (eastRoutes.chainCost_secondMoment hν hX hind l) ?_)
  · apply lintegral_mono
    intro ω
    have hle : boxTime b z (fun e ↦ X e ω) ≤ eastRoutes.chainCost l (fun e ↦ X e ω) :=
      csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (ht _)
    exact ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ zero_le hle 2)
  · apply ENNReal.pow_le_pow_left
    have hlen : l.length * 9 ^ 3 ≤ 1458 * radius z := by
      simp [radius, taxicab] at hl ⊢
      omega
    exact_mod_cast hlen

end Lattice


namespace Lattice

open Filter Topology

/-- The edges of the induced box, without loops, orientation or extra pairs. -/
def boxEdges (b : ℕ) : Set Bond :=
  {e | ∃ x y : Vertex, radius x ≤ b ∧ radius y ≤ b ∧ taxicab x y = 1 ∧ s(x,y) = e}

theorem boxEdges_finite (b : ℕ) : (boxEdges b).Finite := by
  let J := Icc (-(b : ℤ)) (b : ℤ)
  have hJ : J.Finite := finite_Icc _ _
  have hmem (x : Vertex) (hx : radius x ≤ b) : x ∈ J ×ˢ J := by
    change (-(b : ℤ) ≤ x.1 ∧ x.1 ≤ (b : ℤ)) ∧ (-(b : ℤ) ≤ x.2 ∧ x.2 ≤ (b : ℤ))
    unfold radius at hx
    omega
  apply (((hJ.prod hJ).prod (hJ.prod hJ)).image
    (fun p : Vertex × Vertex ↦ s(p.1, p.2))).subset
  rintro _ ⟨x, y, hx, hy, _, rfl⟩
  exact ⟨(x,y), ⟨hmem x hx, hmem y hy⟩, rfl⟩

instance boxEdgesFintype (b : ℕ) : Fintype (boxEdges b) := (boxEdges_finite b).fintype

variable {z : Vertex} {b : ℕ} {w v : Bond → ℝ≥0}

theorem trip_nonempty (hb : radius z + 2 ≤ b) (w : Bond → ℝ≥0) :
    {c | Trip b w 0 z c}.Nonempty := by
  obtain ⟨l, _, h⟩ := detour_chain z hb
  exact ⟨_, h w⟩

theorem Trip.deform {x y : Vertex} {c : ℝ≥0} (h : Trip b w x y c) :
    ∃ f : (Bond → ℝ≥0) → ℝ≥0, Continuous f ∧ f w = c ∧ ∀ v, Trip b v x y (f v) := by
  induction h with
  | stay hx => exact ⟨fun _ ↦ 0, continuous_const, rfl, fun _ ↦ Trip.stay hx⟩
  | step hx hy hxy => exact ⟨_, continuous_apply _, rfl, fun _ ↦ Trip.step hx hy hxy⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hfw, ht⟩ := ih₁
    obtain ⟨g, hg, hgw, hu⟩ := ih₂
    exact ⟨fun v ↦ f v + g v, hf.add hg, by simp only [hfw, hgw], fun v ↦ (ht v).append (hu v)⟩

theorem Trip.compare {x y : Vertex} {c a : ℝ≥0} (h : Trip b w x y c)
    (hvw : ∀ e ∈ boxEdges b, a * v e ≤ w e) :
    ∃ d, Trip b v x y d ∧ a * d ≤ c := by
  induction h with
  | stay hx => exact ⟨_, Trip.stay hx, by simp⟩
  | step hx hy hxy => exact ⟨_, Trip.step hx hy hxy, hvw _ ⟨_, _, hx, hy, hxy, rfl⟩⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨c, hc, hc'⟩ := ih₁
    obtain ⟨d, hd, hd'⟩ := ih₂
    exact ⟨_, hc.append hd, by rw [mul_add]; exact add_le_add hc' hd'⟩

theorem boxTime_compare (hb : radius z + 2 ≤ b) {a : ℝ≥0}
    (hvw : ∀ e ∈ boxEdges b, a * v e ≤ w e) :
    a * boxTime b z v ≤ boxTime b z w := by
  apply le_csInf (trip_nonempty hb w)
  intro c hc
  obtain ⟨d, hd, hdc⟩ := Trip.compare hc hvw
  exact (mul_le_mul_right (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hd) _).trans hdc

theorem boxTime_congr (hb : radius z + 2 ≤ b)
    (h : Set.EqOn w v (boxEdges b)) : boxTime b z w = boxTime b z v := by
  apply le_antisymm
  · simpa using boxTime_compare (v := w) (w := v) (a := 1) hb (fun e he ↦ by rw [one_mul, h he])
  · simpa using boxTime_compare (v := v) (w := w) (a := 1) hb (fun e he ↦ by rw [one_mul, h he])

/-- Continuity for fixed boxes, used in Theorem 4.1. Lower semicontinuity
uses only multiplicative comparison on the finitely many positive edges. -/
theorem boxTime_continuous (hb : radius z + 2 ≤ b) : Continuous (boxTime b z) := by
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · intro w t ht
    have hpos : 0 < boxTime b z w := lt_of_le_of_lt zero_le ht
    obtain ⟨a, hta, ha⟩ := exists_between ((div_lt_one hpos).mpr ht)
    have hall : ∀ᶠ v in 𝓝 w, ∀ e ∈ boxEdges b, a * w e ≤ v e := by
      refine (boxEdges_finite b).eventually_all.mpr ?_
      intro e _
      by_cases he : w e = 0
      · simp [he]
      have he' : a * w e < w e := mul_lt_of_lt_one_left (pos_of_ne_zero he) ha
      exact (continuousAt_const.eventually_lt (continuous_apply e).continuousAt he').mono
        (fun _ h ↦ h.le)
    exact hall.mono fun _ h ↦ (div_lt_iff₀ hpos |>.mp hta).trans_le (boxTime_compare hb h)
  · intro w t ht
    obtain ⟨c, hc, hct⟩ := exists_lt_of_csInf_lt (trip_nonempty hb w) ht
    obtain ⟨f, hf, hfw, htrip⟩ := Trip.deform hc
    rw [← hfw] at hct
    exact (hf.continuousAt.eventually_lt continuousAt_const hct).mono fun v hv ↦
      lt_of_le_of_lt (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (htrip v)) hv


/-- Extend just the edge variables of the finite box by zero. -/
def extend (w : boxEdges b → ℝ≥0) (e : Bond) : ℝ≥0 := by
  classical
  exact if h : e ∈ boxEdges b then w ⟨e, h⟩ else 0

theorem extend_continuous (b : ℕ) :
    Continuous (extend : (boxEdges b → ℝ≥0) → Bond → ℝ≥0) := by
  classical
  apply continuous_pi
  intro e
  by_cases he : e ∈ boxEdges b
  · simp only [extend, dite_eq_left he]
    exact continuous_apply _
  · simp [extend, he]; exact continuous_const

def finiteTime (b : ℕ) (z : Vertex) (w : boxEdges b → ℝ≥0) : ℝ≥0 :=
  boxTime b z (extend w)

theorem finiteTime_continuous (hb : radius z + 2 ≤ b) :
    Continuous (finiteTime b z) :=
  (boxTime_continuous hb).comp (extend_continuous b)

theorem finiteTime_restrict (hb : radius z + 2 ≤ b) (w : Bond → ℝ≥0) :
    finiteTime b z (fun e ↦ w e) = boxTime b z w := by
  refine boxTime_congr hb ?_
  intro e he
  simp [extend, he]

/-- Product law on exactly the unoriented nearest-neighbour edges in the box. -/
def boxLaw (b : ℕ) (ν : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure (boxEdges b → ℝ≥0) :=
  ProbabilityMeasure.pi (fun _ : boxEdges b ↦ ν)

theorem boxLaw_continuous (b : ℕ) : Continuous (boxLaw b) := by
  unfold boxLaw
  fun_prop

/-- (2.4) for the finite product alone. The auxiliary independent coordinates
on non-edges in the proof are integrated out by projection. -/
theorem finiteTime_secondMoment {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws)
    (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    (∫⁻ w, ↑(finiteTime b z w ^ 2) ∂(boxLaw b ν).toMeasure) ≤ (1458 * ↑(radius z)) ^ 2 := by
  let P := Measure.infinitePi (fun _ : Bond ↦ ν.toMeasure)
  let X (e : Bond) (ω : Bond → ℝ≥0) := ω e
  have hX (e : Bond) : HasLaw (X e) ν P :=
    (measurePreserving_eval_infinitePi (fun _ : Bond ↦ ν.toMeasure) e).hasLaw
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : Bond ↦ ν.toMeasure) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  have hr : HasLaw (fun ω (e : boxEdges b) ↦ ω e) (boxLaw b ν) P :=
    (hind.precomp (Subtype.val_injective (p := fun e ↦ e ∈ boxEdges b))).hasLaw_pi
      (μ := fun _ ↦ ν.toMeasure) (fun e ↦ hX e)
  have hm : Measurable (fun w ↦ (↑(finiteTime b z w ^ 2) : ℝ≥0∞)) :=
    ((finiteTime_continuous hb).measurable.pow_const _).coe_nnreal_ennreal
  rw [← hr.lintegral_comp hm.aemeasurable]
  simp_rw [finiteTime_restrict hb]
  exact boxTime_secondMoment hν hX hind z hb


/-! ## Convergence of expectations for a fixed box -/

section Truncation

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {f : A → ℝ≥0}

/-- Truncation of a nonnegative continuous function. -/
def cap (hf : Continuous f) (n : ℝ≥0) : A →ᵇ ℝ≥0 where
  toFun x := min (f x) n
  continuous_toFun := hf.min continuous_const
  map_bounded' := by
    refine ⟨n, fun x y ↦ ?_⟩
    rw [NNReal.dist_eq, abs_le]
    have hb (t : A) : (↑(min (f t) n) : ℝ) ≤ n := NNReal.coe_le_coe.mpr (min_le_right _ _)
    exact ⟨neg_le_sub_iff_le_add.mpr ((hb y).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))),
      sub_le_self _ (NNReal.coe_nonneg _) |>.trans (hb x)⟩

omit [OpensMeasurableSpace A] in
theorem cap_lintegral_lt_top (hf : Continuous f) (n : ℝ≥0) (μ : ProbabilityMeasure A) :
    (∫⁻ x, ↑(cap hf n x) ∂μ.toMeasure) < ∞ := by
  calc
    _ ≤ ∫⁻ _ : A, ↑n ∂μ.toMeasure := lintegral_mono fun _ ↦
      ENNReal.coe_le_coe.mpr (min_le_right _ _)
    _ < ∞ := by simp

theorem cap_lintegral_error (hf : Continuous f) {n : ℝ≥0} (hn : 0 < n)
    (μ : ProbabilityMeasure A) {K : ℝ≥0}
    (hK : (∫⁻ x, ↑(f x ^ 2) ∂μ.toMeasure) ≤ ↑K) :
    (∫⁻ x, ↑(f x) ∂μ.toMeasure) ≤ (∫⁻ x, ↑(cap hf n x) ∂μ.toMeasure) + ↑(K / n) := by
  have hp (t : ℝ≥0) : t ≤ min t n + t ^ 2 / n := by
    rcases le_total t n with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right zero_le
    · apply le_add_left
      rw [le_div_iff₀ hn, sq]
      exact mul_le_mul_right h _
  calc
    _ ≤ ∫⁻ x, ↑(cap hf n x) + (↑(f x ^ 2) : ℝ≥0∞) * (↑n)⁻¹ ∂μ.toMeasure := by
      apply lintegral_mono
      intro x
      have hx := ENNReal.coe_le_coe.mpr (hp (f x))
      rw [ENNReal.coe_add, ENNReal.coe_div hn.ne', div_eq_mul_inv] at hx
      exact hx
    _ ≤ _ := by
      have hmeas : Measurable (fun x ↦ (↑(cap hf n x) : ℝ≥0∞)) :=
        (cap hf n).continuous.measurable.coe_nnreal_ennreal
      rw [lintegral_add_left hmeas, lintegral_mul_const _ (by fun_prop),
        ENNReal.coe_div hn.ne', div_eq_mul_inv]
      exact add_le_add_right (mul_le_mul_left hK _) _

/-- Uniform integrability furnished by a uniform second moment. -/
theorem continuous_mean_of_secondMoment {D : Type*} [TopologicalSpace D]
    (hf : Continuous f) {μ : D → ProbabilityMeasure A} (hμ : Continuous μ)
    (K : ℝ≥0) (hK : ∀ d, (∫⁻ x, ↑(f x ^ 2) ∂(μ d).toMeasure) ≤ ↑K) :
    Continuous fun d ↦ (∫⁻ x, ↑(f x) ∂(μ d).toMeasure).toReal := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, huε⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨m, hm⟩ := exists_nat_gt ((K : ℝ) / ε)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  let n : ℝ≥0 := m
  have hn : 0 < n := by unfold n; exact_mod_cast hm'
  let g (d : D) := ∫⁻ x, ↑(cap hf n x) ∂(μ d).toMeasure
  have hg : Continuous g :=
    (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (cap hf n)).comp hμ
  have hfin (d : D) : g d ≠ ∞ := (cap_lintegral_lt_top hf n _).ne
  refine ⟨fun d ↦ (g d).toReal, ENNReal.continuousOn_toReal.comp_continuous hg hfin, ?_⟩
  intro d
  apply huε
  have hup := cap_lintegral_error hf hn (μ d) (hK d)
  have htop : g d + ↑(K / n) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfin d, ENNReal.coe_ne_top⟩
  have hmean : (∫⁻ x, ↑(f x) ∂(μ d).toMeasure) ≠ ∞ := ne_top_of_le_ne_top htop hup
  have hlo : g d ≤ (∫⁻ x, ↑(f x) ∂(μ d).toMeasure) :=
    lintegral_mono fun _ ↦ ENNReal.coe_le_coe.mpr (min_le_left _ _)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hmean hlo)), sub_lt_iff_lt_add]
  refine (ENNReal.toReal_mono htop hup).trans_lt ?_
  rw [ENNReal.toReal_add (hfin d) ENNReal.coe_ne_top, ENNReal.coe_toReal, add_comm ε]
  apply add_lt_add_right
  rw [NNReal.coe_div, show (n : ℝ) = m by simp [n], div_lt_iff₀ hm', mul_comm]
  exact (div_lt_iff₀ hε).mp hm

end Truncation

/-- Expected finite-box passage time for the normalized class. -/
def finiteMean (b : ℕ) (z : Vertex) (ν : normalizedLaws) : ℝ :=
  (∫⁻ w, ↑(finiteTime b z w) ∂(boxLaw b ν.val).toMeasure).toReal

/-- The fixed upper test converges under weak convergence of the edge law.
This is the first expectation convergence in the proof of Theorem 4.1. -/
theorem finiteMean_continuous (hb : radius z + 2 ≤ b) :
    Continuous (finiteMean b z) := by
  refine continuous_mean_of_secondMoment (finiteTime_continuous hb)
    ((boxLaw_continuous b).comp continuous_subtype_val) ((1458 * ↑(radius z)) ^ 2) ?_
  intro ν
  simpa using finiteTime_secondMoment ν.property z hb


/-! ## Passage times with no box constraint -/

/-- Infimum over all finite walks from the origin. Any such walk is
contained in a box of some natural radius. -/
def passageTime (z : Vertex) (w : Bond → ℝ≥0) : ℝ≥0 :=
  sInf {c | ∃ b, Trip b w 0 z c}

theorem costSet_nonempty (z : Vertex) (w : Bond → ℝ≥0) :
    {c | ∃ b, Trip b w 0 z c}.Nonempty := by
  obtain ⟨c, hc⟩ := trip_nonempty (b := radius z + 2) le_rfl w
  exact ⟨c, _, hc⟩

theorem passageTime_le {c : ℝ≥0} (h : Trip b w 0 z c) :
    passageTime z w ≤ c :=
  csInf_le ⟨0, fun _ _ ↦ zero_le⟩ ⟨b, h⟩

theorem passageTime_le_boxTime (hb : radius z + 2 ≤ b) (w : Bond → ℝ≥0) :
    passageTime z w ≤ boxTime b z w :=
  le_csInf (trip_nonempty hb w) (fun _ h ↦ passageTime_le h)

theorem passageTime_upperSemicontinuous (z : Vertex) :
    UpperSemicontinuous (passageTime z) := by
  intro w t ht
  obtain ⟨c, ⟨b, hc⟩, hct⟩ := exists_lt_of_csInf_lt (costSet_nonempty z w) ht
  obtain ⟨f, hf, hfw, htrip⟩ := hc.deform
  rw [← hfw] at hct
  exact (hf.continuousAt.eventually_lt continuousAt_const hct).mono fun v hv ↦
    lt_of_le_of_lt (passageTime_le (htrip v)) hv

/-- Translate a field to look out from a new starting point. -/
def shift (x : Vertex) (w : Bond → ℝ≥0) : Bond → ℝ≥0 :=
  w ∘ reindex (frame x false false)

theorem Trip.enlarge {x y : Vertex} {c : ℝ≥0} {a : ℕ}
    (h : Trip a w x y c) (hab : a ≤ b) : Trip b w x y c := by
  induction h with
  | stay hx => exact Trip.stay (hx.trans hab)
  | step hx hy hxy => exact Trip.step (hx.trans hab) (hy.trans hab) hxy
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂

theorem Trip.translate {x y : Vertex} {c : ℝ≥0}
    (h : Trip b (shift x w) 0 y c) : Trip (radius x + b) w x (x + y) c := by
  have hbox (u : Vertex) (hu : radius u ≤ b) :
      radius (frame x false false u) ≤ radius x + b :=
    (frame_radius _ _ _ _).trans (Nat.add_le_add_left hu _)
  have h' := trip_reindex (w := w) hbox (fun p q ↦ frame_taxicab x p q false false) h
  rw [frame_zero] at h'
  exact h'

theorem passageTime_add (x y : Vertex) (w : Bond → ℝ≥0) :
    passageTime (x+y) w ≤ passageTime x w + passageTime y (shift x w) := by
  rw [← tsub_le_iff_right]
  apply le_csInf (costSet_nonempty x w)
  rintro c ⟨a, hc⟩
  rw [tsub_le_iff_right, ← tsub_le_iff_left]
  apply le_csInf (costSet_nonempty y (shift x w))
  rintro d ⟨b, hd⟩
  rw [tsub_le_iff_left]
  exact passageTime_le ((hc.enlarge (le_max_left a (radius x + b))).append
    (hd.translate.enlarge (le_max_right _ _)))

/-- Product field. Passage times read only the nearest-neighbour pairs. -/
def field (ν : ProbabilityMeasure ℝ≥0) : Measure (Bond → ℝ≥0) :=
  Measure.infinitePi fun _ : Bond ↦ ν.toMeasure

instance field_isProbabilityMeasure (ν : ProbabilityMeasure ℝ≥0) :
    IsProbabilityMeasure (field ν) := by unfold field; infer_instance

theorem field_eval (ν : ProbabilityMeasure ℝ≥0) (e : Bond) :
    HasLaw (Function.eval e) ν (field ν) :=
  (measurePreserving_eval_infinitePi (fun _ : Bond ↦ ν.toMeasure) e).hasLaw

theorem field_indep (ν : ProbabilityMeasure ℝ≥0) :
    iIndepFun (fun e : Bond ↦ Function.eval e) (field ν) :=
  iIndepFun_infinitePi (P := fun _ : Bond ↦ ν.toMeasure) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

theorem shift_measurePreserving (ν : ProbabilityMeasure ℝ≥0) (x : Vertex) :
    MeasurePreserving (shift x) (field ν) (field ν) where
  measurable := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  map_eq := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Bond ↦ ν.toMeasure) (reindex (frame x false false)).injective

theorem passageTime_secondMoment {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws)
    (z : Vertex) :
    (∫⁻ w, ↑(passageTime z w ^ 2) ∂field ν) ≤ (1458 * ↑(radius z)) ^ 2 := by
  apply le_trans _ (boxTime_secondMoment hν (field_eval ν) (field_indep ν) z le_rfl)
  apply lintegral_mono
  intro w
  exact ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ zero_le
    (passageTime_le_boxTime (z := z) le_rfl w) 2)

/-- Mean bounded by the root second moment, allowing a zero second moment. -/
theorem lintegral_le_of_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ≥0} {B : ℝ≥0∞}
    (hf : Measurable f) (hB : (∫⁻ x, ↑(f x ^ 2) ∂μ) ≤ B ^ 2) :
    (∫⁻ x, ↑(f x) ∂μ) ≤ B := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.coe_nnreal_ennreal.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const,
    measure_univ, ENNReal.one_rpow] at h
  simp only [ENNReal.coe_pow] at hB
  refine (h.trans (ENNReal.rpow_le_rpow hB (by positivity))).trans_eq ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

def expected (ν : normalizedLaws) (z : Vertex) : ℝ≥0∞ :=
  ∫⁻ w, ↑(passageTime z w) ∂field ν.val

theorem expected_le (ν : normalizedLaws) (z : Vertex) :
    expected ν z ≤ 1458 * ↑(radius z) :=
  lintegral_le_of_sq (passageTime_upperSemicontinuous z).measurable
    (passageTime_secondMoment ν.property z)

theorem expected_ne_top (ν : normalizedLaws) (z : Vertex) : expected ν z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp)) (expected_le ν z)

theorem expected_add_le (ν : normalizedLaws) (x y : Vertex) :
    expected ν (x + y) ≤ expected ν x + expected ν y := by
  have hx := (passageTime_upperSemicontinuous x).measurable.coe_nnreal_ennreal
  have hy := (passageTime_upperSemicontinuous y).measurable.coe_nnreal_ennreal
  unfold expected
  rw [← (shift_measurePreserving ν.val x).lintegral_comp hy, ← lintegral_add_left hx]
  exact lintegral_mono fun w ↦ by
    simpa only [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (passageTime_add x y w)

/-! ## The time constant via subadditive expected passage times -/

def meanTime (ν : normalizedLaws) (z : Vertex) : ℝ := (expected ν z).toReal

theorem meanTime_nonneg (ν : normalizedLaws) (z : Vertex) : 0 ≤ meanTime ν z :=
  ENNReal.toReal_nonneg

theorem meanTime_le (ν : normalizedLaws) (z : Vertex) : meanTime ν z ≤ 1458 * radius z := by
  have h : (1458 * ↑(radius z) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  simpa [meanTime, ENNReal.toReal_mul] using ENNReal.toReal_mono h (expected_le ν z)

theorem meanTime_add_le (ν : normalizedLaws) (x y : Vertex) :
    meanTime ν (x + y) ≤ meanTime ν x + meanTime ν y := by
  unfold meanTime
  rw [← ENNReal.toReal_add (expected_ne_top _ _) (expected_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨expected_ne_top _ _, expected_ne_top _ _⟩)
    (expected_add_le ν x y)

theorem meanTime_subadditive (ν : normalizedLaws) (z : Vertex) :
    Subadditive (fun n : ℕ ↦ meanTime ν (n • z)) := by
  intro m n
  simp only [add_smul]
  exact meanTime_add_le ν _ _

theorem meanTime_bddBelow (ν : normalizedLaws) (z : Vertex) :
    BddBelow (range fun n : ℕ ↦ meanTime ν (n • z) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (meanTime_nonneg ν _) (Nat.cast_nonneg _)

/-- The deterministic quantity on the right side of (2.1). -/
def timeConstant (ν : normalizedLaws) (z : Vertex) : ℝ :=
  (meanTime_subadditive ν z).lim

theorem timeConstant_eq_inf (ν : normalizedLaws) (z : Vertex) :
    timeConstant ν z = sInf ((fun n : ℕ ↦ meanTime ν (n • z) / n) '' Ici 1) := by
  rw [timeConstant, Subadditive.lim]

theorem tendsto_meanTime_div (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ meanTime ν (n • z) / n) atTop (𝓝 (timeConstant ν z)) :=
  (meanTime_subadditive ν z).tendsto_lim (meanTime_bddBelow ν z)

theorem timeConstant_nonneg (ν : normalizedLaws) (z : Vertex) : 0 ≤ timeConstant ν z :=
  ge_of_tendsto' (tendsto_meanTime_div ν z) fun _ ↦ div_nonneg (meanTime_nonneg ν _) (Nat.cast_nonneg _)

theorem timeConstant_le_meanTime (ν : normalizedLaws) (z : Vertex) :
    timeConstant ν z ≤ meanTime ν z := by
  simpa [timeConstant] using
    (meanTime_subadditive ν z).lim_le_div (meanTime_bddBelow ν z) (n := 1) one_ne_zero

theorem timeConstant_add_le (ν : normalizedLaws) (x y : Vertex) :
    timeConstant ν (x + y) ≤ timeConstant ν x + timeConstant ν y := by
  refine le_of_tendsto_of_tendsto' (tendsto_meanTime_div ν (x+y))
    ((tendsto_meanTime_div ν x).add (tendsto_meanTime_div ν y)) ?_
  intro n
  simp only [smul_add, ← add_div]
  exact div_le_div_of_nonneg_right (meanTime_add_le ν _ _) (Nat.cast_nonneg n)

theorem timeConstant_le (ν : normalizedLaws) (z : Vertex) :
    timeConstant ν z ≤ 1458 * radius z :=
  (timeConstant_le_meanTime ν z).trans (meanTime_le ν z)

/-- The second inequality of (2.4) on lattice points. -/
theorem timeConstant_lipschitz (ν : normalizedLaws) (x y : Vertex) :
    |timeConstant ν x - timeConstant ν y| ≤ 1458 * radius (x - y) := by
  have h (p q : Vertex) : timeConstant ν p - timeConstant ν q ≤ 1458 * radius (p-q) := by
    rw [sub_le_iff_le_add]
    simpa only [sub_add_cancel] using
      (timeConstant_add_le ν (p-q) q).trans (add_le_add_left (timeConstant_le ν (p-q)) _)
  have hrev : radius (y - x) = radius (x - y) := by
    simp [radius]
    omega
  exact abs_sub_le_iff.mpr ⟨h x y, hrev ▸ h y x⟩

theorem timeConstant_nsmul (ν : normalizedLaws) (z : Vertex) (m : ℕ) :
    timeConstant ν (m • z) = m * timeConstant ν z := by
  by_cases hm : m = 0
  · subst m
    rw [zero_smul, Nat.cast_zero, zero_mul]
    exact le_antisymm (by simpa [radius] using timeConstant_le ν 0) (timeConstant_nonneg ν _)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have ht : Tendsto (fun n : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hm)) tendsto_id
  apply tendsto_nhds_unique (tendsto_meanTime_div ν (m • z))
  refine (((tendsto_meanTime_div ν z).comp ht).const_mul (m : ℝ)).congr fun n ↦ ?_
  simp only [Function.comp_apply, mul_smul, Nat.cast_mul]
  rw [← div_div, mul_div_cancel₀ _ hm']

theorem boxTime_antitone (z : Vertex) (w : Bond → ℝ≥0) :
    Antitone fun n ↦ boxTime (radius z + 2 + n) z w := by
  intro m n hmn
  apply le_csInf (trip_nonempty (by omega : radius z + 2 ≤ radius z + 2 + m) w)
  intro c hc
  exact csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Trip.enlarge hc (Nat.add_le_add_left hmn _))

theorem tendsto_boxTime (z : Vertex) (w : Bond → ℝ≥0) :
    Tendsto (fun n ↦ boxTime (radius z + 2 + n) z w) atTop (𝓝 (passageTime z w)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    exact Eventually.of_forall fun n ↦ hr.trans_le (passageTime_le_boxTime (by omega) w)
  · intro r hr
    obtain ⟨c, ⟨b, hc⟩, hcr⟩ := exists_lt_of_csInf_lt (costSet_nonempty z w) hr
    filter_upwards [eventually_ge_atTop b] with n hn
    exact lt_of_le_of_lt (csInf_le ⟨0, fun _ _ ↦ zero_le⟩
      (hc.enlarge (by omega : b ≤ radius z + 2 + n))) hcr

theorem finiteMean_eq (ν : normalizedLaws) (hb : radius z + 2 ≤ b) :
    finiteMean b z ν = (∫⁻ w, ↑(boxTime b z w) ∂field ν.val).toReal := by
  have hr : HasLaw (fun ω (e : boxEdges b) ↦ ω e) (boxLaw b ν.val) (field ν.val) :=
    ((field_indep ν.val).precomp (Subtype.val_injective (p := fun e ↦ e ∈ boxEdges b))).hasLaw_pi
      (μ := fun _ ↦ ν.val.toMeasure) (fun e ↦ field_eval ν.val e)
  unfold finiteMean
  rw [← hr.lintegral_comp (finiteTime_continuous hb).measurable.coe_nnreal_ennreal.aemeasurable]
  simp_rw [finiteTime_restrict hb]

theorem boxTime_lintegral_le (ν : normalizedLaws) (hb : radius z + 2 ≤ b) :
    (∫⁻ w, ↑(boxTime b z w) ∂field ν.val) ≤ 1458 * ↑(radius z) := by
  exact lintegral_le_of_sq (boxTime_continuous hb).measurable
    (boxTime_secondMoment ν.property (field_eval ν.val) (field_indep ν.val) z hb)

theorem meanTime_le_finiteMean (ν : normalizedLaws) (hb : radius z + 2 ≤ b) :
    meanTime ν z ≤ finiteMean b z ν := by
  rw [finiteMean_eq ν hb]
  have ht : (1458 * ↑(radius z) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ht (boxTime_lintegral_le ν hb))
    (lintegral_mono fun w ↦ ENNReal.coe_le_coe.mpr (passageTime_le_boxTime hb w))

/-- Increasing the box recovers the infinite-volume expectation, including
laws whose ordinary first moment is infinite. -/
theorem tendsto_finiteMean (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n ↦ finiteMean (radius z + 2 + n) z ν) atTop (𝓝 (meanTime ν z)) := by
  let F (n : ℕ) (w : Bond → ℝ≥0) := (↑(boxTime (radius z + 2 + n) z w) : ℝ≥0∞)
  have ht : (1458 * ↑(radius z) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  have h : Tendsto (fun n ↦ ∫⁻ w, F n w ∂field ν.val) atTop (𝓝 (expected ν z)) := by
    apply lintegral_tendsto_of_tendsto_of_antitone
    · intro n
      exact (boxTime_continuous (show radius z + 2 ≤ radius z + 2 + n by omega)).measurable.coe_nnreal_ennreal.aemeasurable
    · exact Eventually.of_forall fun w _ _ h ↦ ENNReal.coe_le_coe.mpr (boxTime_antitone z w h)
    · exact ne_top_of_le_ne_top ht (boxTime_lintegral_le ν le_rfl)
    · exact Eventually.of_forall fun w ↦ ENNReal.continuous_coe.continuousAt.tendsto.comp
        (tendsto_boxTime z w)
  exact ((ENNReal.tendsto_toReal (expected_ne_top ν z)).comp h).congr
    fun n ↦ (finiteMean_eq ν (z := z) (b := radius z + 2 + n) (by omega)).symm

theorem Trip.reverse {x y : Vertex} {c : ℝ≥0} (h : Trip b w x y c) :
    Trip b w y x c := by
  induction h with
  | stay hx => exact Trip.stay hx
  | step hx hy hxy =>
    rw [Sym2.eq_swap]
    exact Trip.step hy hx (by simp [taxicab] at hxy ⊢; omega)
  | append _ _ ih₁ ih₂ =>
    rw [add_comm]
    exact ih₂.append ih₁

theorem passageTime_reverse_le (z : Vertex) (w : Bond → ℝ≥0) :
    passageTime (-z) w ≤ passageTime z (shift (-z) w) := by
  apply le_csInf (costSet_nonempty _ _)
  rintro c ⟨b, hc⟩
  have ht := hc.translate.reverse
  rw [neg_add_cancel] at ht
  exact passageTime_le ht

theorem expected_neg (ν : normalizedLaws) (z : Vertex) : expected ν (-z) = expected ν z := by
  have h (x : Vertex) : expected ν (-x) ≤ expected ν x := by
    unfold expected
    rw [← (shift_measurePreserving ν.val (-x)).lintegral_comp
      (passageTime_upperSemicontinuous x).measurable.coe_nnreal_ennreal]
    exact lintegral_mono fun w ↦ ENNReal.coe_le_coe.mpr (passageTime_reverse_le x w)
  exact le_antisymm (h _) (by simpa using h (-z))

theorem timeConstant_neg (ν : normalizedLaws) (z : Vertex) :
    timeConstant ν (-z) = timeConstant ν z := by
  simp only [timeConstant_eq_inf, smul_neg, meanTime, expected_neg]

theorem meanTime_upperSemicontinuous (z : Vertex) :
    UpperSemicontinuous (fun ν ↦ meanTime ν z) := by
  intro ν t ht
  obtain ⟨n, hn⟩ := ((tendsto_finiteMean ν z).eventually (gt_mem_nhds ht)).exists
  have hb : radius z + 2 ≤ radius z + 2 + n := by omega
  exact ((finiteMean_continuous hb).continuousAt.eventually_lt continuousAt_const hn).mono
    fun ν' h ↦ (meanTime_le_finiteMean ν' hb).trans_lt h

theorem timeConstant_upperSemicontinuous (z : Vertex) :
    UpperSemicontinuous (fun ν ↦ timeConstant ν z) := by
  intro ν t ht
  obtain ⟨n, hn, hpos⟩ := (((tendsto_meanTime_div ν z).eventually (gt_mem_nhds ht)).and
    (eventually_gt_atTop 0)).exists
  have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
  have h := (meanTime_upperSemicontinuous (n • z)) ν (t * n) ((div_lt_iff₀ hpos').mp hn)
  exact h.mono fun ν' h' ↦
    ((meanTime_subadditive ν' z).lim_le_div (meanTime_bddBelow ν' z) hpos.ne').trans_lt
      ((div_lt_iff₀ hpos').mpr h')

end Lattice
end ProofAtlas.FPP

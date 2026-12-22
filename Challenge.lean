import ProofAtlas.FPP.ExtendedMoment
import ProofAtlas.FPP.Selection
import ProofAtlas.FPP.PolarEval
import ProofAtlas.FPP.AbsoluteSeparation
import ProofAtlas.FPP.MassTable
import ProofAtlas.FPP.DenseShapes
import ProofAtlas.FPP.RadiusBox
import ProofAtlas.FPP.NonIdentifiability
import ProofAtlas.FPP.PrefixSeparation
import ProofAtlas.FPP.InfiniteSupport
import ProofAtlas.FPP.ExplicitBox
import ProofAtlas.FPP.FirstLevel
import ProofAtlas.FPP.AtomDistance
import ProofAtlas.FPP.SharpDimension
import ProofAtlas.FPP.ContactCriterion
import ProofAtlas.FPP.InfiniteInterpolation
import ProofAtlas.FPP.Endpoint
import ProofAtlas.FPP.Rectangle
import ProofAtlas.FPP.StageGap
import ProofAtlas.FPP.FiniteBox
import ProofAtlas.FPP.Modulus
import ProofAtlas.FPP.PolarDistance
import ProofAtlas.FPP.Dimension
import ProofAtlas.FPP.LawNorm
import ProofAtlas.FPP.Computed
import ProofAtlas.FPP.Occurrence
import ProofAtlas.FPP.Subcritical
import ProofAtlas.FPP.Uniform
import ProofAtlas.FPP.Certificate
import ProofAtlas.FPP.Interior
import ProofAtlas.FPP.Upper
import ProofAtlas.FPP.Detours
import ProofAtlas.FPP.Row

/-! Fixed checkpoint statements. Each has a checked proof so that the challenge
itself also builds without introducing axioms or holes. -/

open MeasureTheory
namespace ProofAtlas.Checkpoints

theorem radialMinimum {V : Type*} [Fintype V] [Nonempty V] {n : ℚ}
    (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) :
    IsLeast (FPP.scaleCost n L U g '' Set.Ici 0) (FPP.rowValue n L U g) :=
  FPP.rowValue_isLeast hn L U g

open scoped ENNReal NNReal

theorem weakCompactness : IsCompact FPP.normalizedLaws :=
  FPP.normalizedLaws_compact

open FPP FPP.Lattice in
theorem passageMoment {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws)
    (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    (∫⁻ w, ↑(finiteTime b z w ^ 2) ∂(boxLaw b ν).toMeasure) ≤ (1458 * ↑(radius z)) ^ 2 :=
  finiteTime_secondMoment hν z hb

open Filter Topology

open FPP FPP.Lattice in
theorem upperTable {α : Type*} {l : Filter α}
    {ν : normalizedLaws} {x : Direction} {laws : α → normalizedLaws}
    {dirs : α → Direction} {levels : α → ℕ}
    (hν : Tendsto laws l (𝓝 ν)) (hx : Tendsto dirs l (𝓝 x)) (hn : Tendsto levels l atTop)
    {a : ℝ} (ha : planeTime ν x.val < a) :
    ∀ᶠ i in l, upper (laws i) (dirs i) (levels i) < a :=
  upper_eventually_lt hν hx hn ha

open FPP FPP.Lattice in
theorem directional (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ ∫ w, |travel (n • z) w / (n : ℝ) - timeConstant ν z| ∂field ν.val)
      atTop (𝓝 0) :=
  tendsto_travel_L1 ν z

open FPP FPP.Lattice in
theorem lowerCertificate {H ℓ : ℕ} {a δ : ℝ} {q : Plane →ₗ[ℝ] ℝ}
    (ν : normalizedLaws) (hH : 0 < H) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖) (hδ : 0 < δ) (sep : 4*a ≤ δ * H)
    (rare : field ν.val (crossing H ℓ q δ) ≤ threshold H a δ) (v : Plane) :
    q v ≤ planeTime ν v :=
  lower_certificate ν hH hℓ ha hq hδ sep rare v

open FPP FPP.Lattice in
theorem interiorCertificate {q : Plane →ₗ[ℝ] ℝ} {a δ : ℝ}
    (ν : normalizedLaws) (ha : 0 ≤ a) (hq : ∀ u, q u ≤ a * ‖u‖) (hδ : 0 < δ)
    (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u) :
    ∃ H ℓ : ℕ, 0 < H ∧ 0 < ℓ ∧ 4*a ≤ δ*H ∧
      ∀ᶠ ν' in 𝓝 ν.val, field ν' (crossing H ℓ q δ) < threshold H a δ :=
  interior_certificate ν ha hq hδ slack

open FPP FPP.Lattice in
theorem subcritical (ν : normalizedLaws) (h : 0 < timeConstant ν east) :
    ν.val {0} < bondThreshold :=
  subcritical_of_positive ν h

open FPP FPP.Lattice in
theorem uniformGap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ν : normalizedLaws) (x : Direction), upper ν x n - lower ν x n < ε :=
  uniform_gap hε

open scoped Pointwise

open FPP FPP.Lattice in
theorem firstPassage {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν : ProbabilityMeasure ℝ≥0, ν {0} < bondThreshold ∧ momentSq ν ≠ ∞ ∧
      ∀ᵐ w ∂field ν, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ t : ℝ in atTop,
        ((1-ε)*t) • K ⊆ wetRegion w t ∧ wetRegion w t ⊆ ((1+ε)*t) • K) ↔
      0 ∈ interior K ∧ BddAbove (Set.range (test K)) :=
  occurrence_criterion hk hc

open FPP FPP.Lattice in
theorem optimalMoment {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (ho : 0 ∈ interior K) :
    (BddAbove (Set.range (test K)) ∧
      IsLeast (shapeMoments K) (sSup (Set.range (test K))) ∧
      sSup (Set.range (test K)) = sInf (shapeMoments K) ∧
      Tendsto (test K) atTop (𝓝 (sSup (Set.range (test K))))) ∨
    (¬ BddAbove (Set.range (test K)) ∧ shapeMoments K = ∅ ∧
      Tendsto (test K) atTop atTop) :=
  optimal_moment hk hc ho

open FPP FPP.Lattice in
theorem sparseFamily {n : ℕ} {F : Finset (Grid n → ℚ)} (hF : F ∈ family n)
    {z : Grid n → ℚ} (hz : z ∈ F) : (Finset.univ.filter fun v => z v ≠ 0).card ≤ 2 :=
  family_sparse hF hz

open FPP FPP.Lattice in
theorem rationalTest (K : Set Plane) (k : ℕ) (g : Grid (k+1) → ℚ)
    (hg : ∀ p, (g p : ℝ) = radial K (direction (Nat.succ_pos k) p)) :
    (testRat k g : ℝ) = test K k :=
  testRat_eq K k g hg

open FPP FPP.Lattice in
theorem convergence : NormalizedLimit := normalized_limit

open scoped ContDiff

open FPP FPP.Lattice in
theorem phaseThreshold (ν : normalizedLaws) :
    0 < timeConstant ν east ↔ ν.val {0} < bondThreshold :=
  positive_iff_subcritical ν

open FPP FPP.Lattice in
theorem uniqueLimitShape (ν : AdmissibleLaw) :
    ∃! K : Set Plane, IsCompact K ∧ ∀ᵐ w ∂field ν.val, ShapeInclusions K w :=
  exists_unique_limitShape ν

open FPP FPP.Lattice in
theorem polarDistance {c : ℝ≥0} (K : Set Plane) (hc : 0 < c) (k : ℕ) :
    |budgetDistance K c - polygonDistance K c k| ≤ (c : ℝ) * errorRat k :=
  polar_distance_bound K hc k

open FPP FPP.Lattice in
theorem finiteBox {x : Vertex} (ε : ℚ) (hε : 0 < ε) (ν : normalizedLaws)
    (hx : windowStart ε hε ≤ radius x) :
    let n := firstLevel (ε/2) (half_pos hε) + 1
    (finiteMean (radius x + n + 2) x ν - timeConstant ν x) / radius x < (ε : ℝ) :=
  windowStart_spec ε hε ν hx

open FPP FPP.Lattice ProbabilityTheory in
theorem modulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν ρ : normalizedLaws} {X Y : Ω → ℝ≥0} {t : ℝ≥0}
    (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hpr : P {ξ | (t : ℝ) < |(X ξ : ℝ) - Y ξ|} ≤ t)
    (ε : ℚ) (hε : 0 < ε) (ht : (t : ℝ) ≤ (couplingTolerance ε hε : ℝ)) (x : Direction) :
    |planeTime ν x.val - planeTime ρ x.val| < (ε : ℝ) :=
  computed_modulus hX hY hlX hlY hpr ε hε ht x

open FPP FPP.Lattice in
theorem finiteLawContinuity {M b : ℝ} {a ρ : ℝ≥0}
    (hM : 0 < M) (hb : 0 < b) (ha : 0 < a) (hρ : ρ < bondThreshold) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (ν ν' : AdmissibleLaw) (u v : LabelData k),
      LabelPatch M b a ρ ν u → LabelPatch M b a ρ ν' v → ∀ x : Plane,
        |lawTime ν x - lawTime ν' x| ≤ C * dist u v * ‖x‖ :=
  labelled_lipschitz hM hb ha hρ

open FPP.Lattice MeasureTheory.Measure in
theorem upperDimension {d : ℕ} (k : ℕ) (S : Fin d → ℝ) :
    dimH (radialData k S) ≤ min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radialData_le k S

open FPP Set in
theorem mirandaBox {ι : Type*} [Fintype ι] {a b : ι → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (h : ∀ i, a i < b i) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i < 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 < f x i) :
    ∃ x ∈ Icc a b, f x = 0 :=
  miranda h hf hl hr

open FPP.Lattice Set in
theorem diamondContact :
    StrictMonoOn contactThreshold (Icc (0:ℝ) 1) ∧
    LipschitzOnWith 1 contactThreshold (Icc (0:ℝ) 1) ∧
    0 < contactThreshold 0 ∧ contactThreshold 1 = 1 ∧
    ∀ (ν : AdmissibleLaw) (M : ℝ≥0), (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 M) →
      ∀ s ∈ Icc (0:ℝ) 1, lawTime ν (diamondPoint s) = 1 ↔ contactThreshold s ≤ ν.val {1} :=
  diamond_contact

open FPP.Lattice in
theorem nearAxis :
    lawTime (twoPoint (1-(2:ℝ≥0)⁻¹^60)) (diamondPoint (1-2/(2^20:ℝ))) = 1 :=
  Oriented.example_near_axis_contact

open FPP.Lattice Set in
theorem commonBox {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) {ε : ℝ≥0} (hε : 0 < ε) : RadialBox k S ε :=
  radial_box hk hs hi hd hε

open FPP.Lattice Set MeasureTheory.Measure in
theorem sharpDimension {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S) :
    dimH (radialData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radialData hk hs hi

open FPP.Lattice FPP.Interpolation Set TopologicalSpace in
theorem simultaneousRadii {ε r : ℝ} {s : ℕ → ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1+ε) ∧
      ∃ ν : Data lo hi → AdmissibleLaw, Continuous ν ∧
        (∀ y, ∀ᵐ (x : ℝ≥0) ∂(ν y).val.toMeasure, (x : ℝ) ∈ Icc 1 (1+ε)) ∧
        (∀ y j, lawTime (ν y) (diamondPoint (s j)) = (y j).val) ∧
        (∀ y t, t ∈ Icc (0:ℝ) 1 → (lawTime (ν y) (diamondPoint t) = 1 ↔ t ≤ r)) ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∃ e : (ℕ → unitInterval) ≃ₜ Data lo hi,
          IsClosedEmbedding (fun x ↦ compactShape (ν (e x))) :=
  infinite_interpolation hstart ha ht hr hε

open FPP.Lattice FPP.Lattice.Examples in
theorem rectangleExcluded : ¬ Occurs rectangle :=
  rectangle_excluded

open FPP.Exclusion in
theorem finiteSeparation {k n : ℕ} {P : Code} {δ : ℚ} {Y : Fin (2*k) → ℚ × ℚ}
    (hk : 0 < k) (hp : valid P 1) (h : GapTest k P δ Y n) :
    Gap k P δ Y :=
  gap_sound hk hp h

open FPP.Lattice Set in
theorem rationalGaugeBox {d k : ℕ} {S : Fin d → ℚ} {ε : ℚ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    BoxSearch.Realized k S ε (rationalBox k S ε hk hs hi hd hε) :=
  rationalBox_spec hk hs hi hd hε

open FPP.Lattice Set MeasureTheory.Measure in
theorem radiusDimension {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S) :
    dimH (radiiData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radiiData hk hs hi

open FPP.Lattice Set in
theorem rationalRadiusBox {d k : ℕ} {S : Fin d → ℚ} {ε : ℚ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    let V := rationalRadiiBox k S ε hk hs hi hd hε
    RealizedRadii k (fun i => S i) (ε:ℝ).toNNReal
      (fun i => ((V i).1:ℝ)) (fun i => ((V i).2:ℝ)) :=
  rationalRadiiBox_spec hk hs hi hd hε

open FPP FPP.Lattice in
theorem smoothAgreement {d : ℕ} {ε : ℝ≥0} (V : Fin d → Direction) (hε : 0 < ε) :
    ∃ μ ν : AdmissibleLaw, SmoothDensity μ.val (1+ε) ∧ SmoothDensity ν.val (1+ε) ∧
      limitShape μ ≠ limitShape ν ∧ ∀ i,
        FPP.radius (limitShape μ) (V i) = FPP.radius (limitShape ν) (V i) :=
  smooth_nonidentification V hε

open FPP.Lattice Set in
theorem smoothPolynomials {d : ℕ} {S : Fin d → ℝ} {ε : ℝ≥0}
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hε : 0 < ε) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => rayRadius ν (S i)) P = 0) :
    P = 0 :=
  smooth_rayRadius_polynomial hs hi hε hp

open FPP.Lattice FPP.Interpolation in
theorem radialSigns {s : ℕ → ℝ} {ε r : ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) (σ : ℕ → Ordering) :
    ∃ μ ν : AdmissibleLaw, Window μ ε ∧ Window ν ε ∧
      (∀ t, lawTime μ (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      (∀ t, lawTime ν (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      ∀ n, Signed (σ n) (radialFactor μ (s n)) (radialFactor ν (s n)) :=
  prescribed_signs hstart ha ht hr hε σ

open FPP FPP.Lattice FPP.Interpolation Set in
theorem finiteAgreement {ε : ℝ} {D : Set Direction} (hD : D.Finite) (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧ NoFiniteLaw (limitShape (ν y)) ∧
          ∀ v ∈ D, FPP.radius (limitShape μ) v = FPP.radius (limitShape (ν y)) v :=
  finite_agreement hD hε

open FPP.Lattice FPP.Interpolation FPP.Exclusion Set Metric in
theorem infiniteSupport :
    IsCompact body ∧ Convex ℝ body ∧ body = limitShape law ∧
    (∀ᵐ t ∂law.val.toMeasure, t ∈ Icc (1:ℝ≥0) 2 ∧ ∃ q : ℚ, (q:ℝ) = t) ∧
    (∀ᵐ w ∂field law.val, ShapeInclusions body w) ∧
    (∀ (ν : ProbabilityMeasure ℝ≥0) (k : ℕ), FewAtoms ν k →
      ∀ᵐ w ∂field ν, ¬ShapeInclusions body w) ∧
    ∀ ε : ℚ, ∀ hε : 0 < ε,
      valid (approximateLaw ε hε) 1 ∧
      tvDist law.val.toMeasure (edgeLaw (X (approximateLaw ε hε))).val.toMeasure < (ε:ℝ) ∧
      (rationalHull (approximateBody ε hε)).Nonempty ∧
      hausdorffDist (rationalHull (approximateBody ε hε)) body < (ε:ℝ) :=
  computable_infinite_support

open FPP.Lattice FPP.Lattice.Examples Set in
theorem threeGauges {a b c : ℝ}
    (ha : a ∈ Icc ((2:ℝ)⁻¹^78) ((2:ℝ)⁻¹^76))
    (hb : b ∈ Icc ((2:ℝ)⁻¹^106) ((2:ℝ)⁻¹^102))
    (hc : c ∈ Icc ((2:ℝ)⁻¹^110) ((2:ℝ)⁻¹^109)) :
    (∃ x ∈ Icc left right, FewAtoms (inputLaw x).val 2 ∧
      (∀ᵐ t ∂(inputLaw x).val.toMeasure, t ∈ Icc 1 2) ∧ realizes (inputLaw x) a b c) ∧
    (∃ x ∈ Icc left right, SmoothDensity (inputSmooth x).val 2 ∧ realizes (inputSmooth x) a b c) :=
  explicit_box ha hb hc

open FPP FPP.Lattice FPP.Lattice.Examples in
theorem levelOne (K : Set Plane) : test K 0 = firstMax K / 1458 :=
  first_evaluation K

open FPP FPP.Lattice in
theorem extendedMoment {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K) :
    Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop
      (𝓝 (⨆ k, ENNReal.ofReal (test K k))) ∧
    (⨆ k, ENNReal.ofReal (test K k)) = optimalScale K ∧
    (optimalScale K ≠ ⊤ → ∃ ν : AdmissibleLaw,
      (∀ᵐ w ∂field ν.val, ShapeInclusions K w) ∧ (momentScale ν.val : ℝ≥0∞) = optimalScale K) :=
  extended_moment hk hc ho

open FPP FPP.Lattice Set in
theorem recovery {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) :
    Tendsto (selectedLaw K ∘ recoveryIndex K) atTop (𝓝 (recoveredLaw K)) ∧
    ∃ ν : AdmissibleLaw, ν.val = recoveredLaw K ∧ limitShape ν = K ∧
      (momentScale ν.val:ℝ) = sInf (realizingMoments K) ∧
      ∀ᵐ w ∂field ν.val, ShapeInclusions K w :=
  recoveredLaw_spec hk hc ho hb

open FPP FPP.Lattice FPP.Lattice.PolyEval FPP.Exclusion in
theorem polarEstimate (S : Finset (ℚ × ℚ)) (h : (0 : Plane) ∈ interior (rationalHull S))
    (r ε : ℚ) (hr : 0 < r) (hε : 0 < ε) :
    |budgetDistance (rationalHull S) (r : ℝ).toNNReal - estimate S r ε hr hε| < ε :=
  estimate_spec S h r ε hr hε

open FPP.Lattice Set in
theorem finiteDensity :
    range compactShape ⊆ closure (compactShape '' {ρ : AdmissibleLaw | ∃ k, FewAtoms ρ.val k}) :=
  finite_shapes_dense

open FPP FPP.Lattice FPP.Interpolation Set in
theorem almostSureAgreement {D : Set Direction} (hD : D.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      (∀ᵐ w ∂field μ.val, ShapeInclusions (limitShape μ) w) ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧
          (∀ᵐ w ∂field (ν y).val, ShapeInclusions (limitShape (ν y)) w) ∧
          (∀ ρ : ProbabilityMeasure ℝ≥0, ∀ k : ℕ, FewAtoms ρ k →
            ∀ᵐ w ∂field ρ, ¬ShapeInclusions (limitShape (ν y)) w) ∧
          ∀ v ∈ D, FPP.radius (limitShape μ) v = FPP.radius (limitShape (ν y)) v :=
  finite_agreement_ae hD hε

open FPP.Exclusion Set in
theorem rationalMasses (ε : ℚ) (hε : 0 < ε) :
    (∀ v ∈ approximateMasses ε hε, v.1 ∈ Icc (1:ℚ) 2 ∧ 0 < v.2) ∧
    (∑ v ∈ approximateMasses ε hε, v.2) = 1 ∧
    ∀ S : Set ℝ≥0, MeasurableSet S →
      |(law.val S : ℝ) - ∑ v ∈ approximateMasses ε hε,
        S.indicator (fun _ ↦ (v.2:ℝ)) (v.1:ℝ).toNNReal| < (ε:ℝ)/2 :=
  approximateMasses_spec ε hε

end ProofAtlas.Checkpoints

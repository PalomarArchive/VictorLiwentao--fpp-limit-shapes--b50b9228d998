module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Limit shapes of planar i.i.d. first-passage percolation

Give the edges of the square lattice independent random times with a common law `ν` on `[0, ∞)`.
The passage time of a vertex is the least total time of a walk from the origin. Rescaled by the
time, the set of vertices reached converges to a compact convex set, the limit shape. Auffinger,
Damron and Hanson ask which compact convex sets occur.

* `limitShape_existsUnique`: each admissible law has exactly one compact limit shape. This is the
  classical shape theorem. It confirms that `IsLimitShape` is the intended notion.
* `radial_criterion`: a compact convex set `K` occurs exactly when the origin is an interior point
  and an explicit sequence `test K` of finite tests on its radii is bounded.
* `optimal_moment`: the supremum of the tests is their limit and the least moment scale of a law
  with limit shape `K`. If the tests are unbounded, they tend to infinity.
* `tests_sparse`: the tests use rational linear forms with at most two nonzero coefficients.
* `radial_dimension`, `radial_box`: laws on at most `k` points realize a set of Hausdorff
  dimension `min d (2k-1)` for `d` inequivalent radii, and all values in some box if `d ≤ 2k-1`.
* `infinite_interpolation`: one law can match prescribed values in infinitely many directions.
* `infinite_support`: some limit shape is not the limit shape of any finitely supported law.

The linear forms do not depend on `K` or on an unknown law, and a computer can list their
coefficients from the level. The criterion needs infinitely many levels. It does not decide whether a given
set, such as the square, occurs.
-/

@[expose] public noncomputable section
namespace FirstPassageShapes
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal Pointwise ContDiff

/-! ### Passage times and limit shapes -/

abbrev Plane := ℝ × ℝ
abbrev Vertex := ℤ × ℤ

/-- Unordered pairs of vertices. Only the edges of the lattice are used by walks. -/
abbrev Bond := Sym2 Vertex

/-- The square lattice: neighbours have `ℓ¹` distance one. -/
def lattice : SimpleGraph Vertex where
  Adj x y := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1
  symm := ⟨fun x y h => by
      rw [← Int.natAbs_neg, ← Int.natAbs_neg (y.2 - x.2), Int.neg_sub, Int.neg_sub]
      exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The least total time of a walk from the origin to `z`. -/
def passageTime (w : Bond → ℝ≥0) (z : Vertex) : ℝ≥0 :=
  ⨅ p : lattice.Walk 0 z, (p.edges.map w).sum

/-- Independent edge times with the common law `ν`. -/
def environment (ν : ProbabilityMeasure ℝ≥0) : Measure (Bond → ℝ≥0) :=
  Measure.infinitePi fun _ : Bond => (ν : Measure ℝ≥0)

/-- The union of the closed unit squares centred at the vertices reached by time `t`. The norm of
the plane is the maximum norm. -/
def reached (w : Bond → ℝ≥0) (t : ℝ) : Set Plane :=
  {x | ∃ z : Vertex, passageTime w z ≤ t ∧ ‖x - ((z.1 : ℝ), (z.2 : ℝ))‖ ≤ 1 / 2}

/-- The rescaled sets `reached w t / t` converge to `K`, in the sense of the shape theorem. -/
def ConvergesTo (w : Bond → ℝ≥0) (K : Set Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ t : ℝ in atTop,
    ((1 - ε) * t) • K ⊆ reached w t ∧ reached w t ⊆ ((1 + ε) * t) • K

/-- The uniform law on the unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform, Real.volume_Ioc]⟩

/-- The probability that the origin lies in an infinite cluster if each edge is open independently
with probability `p`. An edge is open if its uniform variable is at most `p`. -/
def percolation (p : ℝ≥0) : ℝ≥0∞ :=
  Measure.infinitePi (fun _ : Bond => uniform)
    {u | {z | ∃ q : lattice.Walk 0 z, ∀ e ∈ q.edges, u e ≤ p}.Infinite}

/-- The critical probability of bond percolation on the square lattice. -/
def criticalProbability : ℝ≥0 := sInf {p | 0 < percolation p}

/-- The minimum of four times. -/
def fourMin (t : Fin 4 → ℝ≥0) : ℝ≥0 := min (min (t 0) (t 1)) (min (t 2) (t 3))

/-- The second moment of the minimum of four independent times. -/
def fourMoment (ν : ProbabilityMeasure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ t, ↑(fourMin t ^ 2) ∂Measure.pi fun _ : Fin 4 => (ν : Measure ℝ≥0)

/-- The moment condition and the subcritical condition of the shape theorem. -/
def Admissible (ν : ProbabilityMeasure ℝ≥0) : Prop :=
  fourMoment ν ≠ ⊤ ∧ ν {0} < criticalProbability

/-- The law `ν` is admissible and the compact set `K` is almost surely its limit shape. -/
def IsLimitShape (ν : ProbabilityMeasure ℝ≥0) (K : Set Plane) : Prop :=
  Admissible ν ∧ IsCompact K ∧ ∀ᵐ w ∂environment ν, ConvergesTo w K

/-- The moment scales `(𝔼 min(t₁,t₂,t₃,t₄)²)^(1/2)` of the laws with limit shape `K`. -/
def momentScales (K : Set Plane) : Set ℝ :=
  {m | ∃ ν, IsLimitShape ν K ∧ Real.sqrt (fourMoment ν).toReal = m}

/-! ### The tests: laws of level `n`

A law of level `n` has the values `i/n` for `0 ≤ i ≤ n⁵` and probabilities that are multiples of
`1/n⁸`. All definitions until `testForms` are finite computations with rational numbers. -/

abbrev Value (n : ℕ) := Fin (n ^ 5 + 1)

/-- The probabilities of a law of level `n`, multiplied by `n⁸`. -/
abbrev Counts (n : ℕ) := Value n → Fin (n ^ 8 + 1)

variable {n : ℕ}

def value (i : Value n) : ℚ := (i.val : ℚ) / n

def weight (c : Counts n) (i : Value n) : ℚ := ((c i).val : ℚ) / (n : ℚ) ^ 8

def minValue (s : Fin 4 → Value n) : ℚ :=
  min (min (value (s 0)) (value (s 1))) (min (value (s 2)) (value (s 3)))

/-- The laws of level `n` whose minimum of four samples has second moment at most one. -/
def levelLaws (n : ℕ) : Finset (Counts n) :=
  Finset.univ.filter fun c => (∑ i, (c i).val) = n ^ 8 ∧
    ∑ s : Fin 4 → Value n, minValue s ^ 2 * ∏ j, weight c (s j) ≤ 1

/-- Edge values given on a finite set `S` and zero elsewhere. -/
def extend (S : Finset Bond) (s : S → Value n) (e : Bond) : ℚ :=
  if he : e ∈ S then value (s ⟨e, he⟩) else 0

/-- The expectation of `f` for independent edge values on `S`. -/
def expectation (c : Counts n) (S : Finset Bond) (f : (S → Value n) → ℚ) : ℚ :=
  ∑ s, f s * ∏ i, weight c (s i)

/-- The edge lists of the self-avoiding paths from `x` to `y` in `V`, found by a search with at
most `d` steps. -/
def search : ℕ → Finset Vertex → Vertex → Vertex → Finset (List Bond)
  | 0, _, _, _ => ∅
  | d + 1, V, x, y =>
    if y ∉ V then ∅
    else if x = y then {[]}
    else V.biUnion fun z =>
      if (z.1 - y.1).natAbs + (z.2 - y.2).natAbs = 1 then
        (search d (V.erase y) x z).image (List.cons s(z, y))
      else ∅

def paths (V : Finset Vertex) (x y : Vertex) : Finset (List Bond) := search V.card V x y

/-- The maximum norm of a vertex. -/
def size (x : Vertex) : ℕ := max x.1.natAbs x.2.natAbs

/-! ### The tests: upper bounds for the time constant

The time constant is the limit of the mean passage time per unit of length. For the laws of a
level, whose minimum of four samples has second moment at most one, it is at most 1458 in each
direction of maximum norm one. -/

def box (b : ℕ) : Finset Vertex := Finset.Icc (-(b : ℤ)) b ×ˢ Finset.Icc (-(b : ℤ)) b

def boxEdges (b : ℕ) : Finset Bond :=
  ((box b ×ˢ box b).filter fun a =>
    (a.1.1 - a.2.1).natAbs + (a.1.2 - a.2.2).natAbs = 1).image fun p => s(p.1, p.2)

/-- The least cost of a self-avoiding path from the origin to `z` in the box of radius `b`. -/
def boxTime (b : ℕ) (z : Vertex) (cost : Bond → ℚ) : ℚ :=
  let L := paths (box b) 0 z
  if h : L.Nonempty then L.inf' h fun l => (l.map cost).sum else 0

/-- The points of the boundary of `[-1,1]²` with coordinates in `n⁻¹ℤ`, given by numerators. -/
abbrev Grid (n : ℕ) := {p : Icc (-(n : ℤ)) (n : ℤ) × Icc (-(n : ℤ)) (n : ℤ) //
  max |p.1.val| |p.2.val| = (n : ℤ)}

/-- The bound from the mean passage time to `z` in the box of radius `b`, with corrections for
the direction and the discretization. -/
def upperCandidate (c : Counts n) (p : Grid n) (g : Vertex × ℕ) : ℚ :=
  let z := g.1
  let b := g.2
  let d (x y : ℤ) := |(x : ℚ) / n - (size z : ℚ)⁻¹ * y|
  expectation c (boxEdges b) (fun s => boxTime b z (extend (boxEdges b) s)) / size z +
    1458 * max (d p.1.1.val z.1) (d p.1.2.val z.2) +
    (1 + 2 * 1458) * (4 * b * (2 * b + 1) : ℕ) / n

/-- The upper bound at a grid point: the least candidate with a box of radius at most `n`. -/
def upper (c : Counts n) (p : Grid n) : ℚ :=
  (insert 1458 (((box n ×ˢ Finset.range (n + 1)).filter fun g =>
    0 < size g.1 ∧ size g.1 + 2 ≤ g.2).image (upperCandidate c p))).min'
      (Finset.insert_nonempty _ _)

/-! ### The tests: lower bounds for the time constant -/

/-- The vertices within `H * l` of the starting cell `[0, l)²`. -/
def window (H l : ℕ) : Finset Vertex :=
  let s := Finset.Ico (-(H : ℤ) * l) ((l : ℤ) + (H : ℤ) * l)
  s ×ˢ s

/-- Some path from the starting cell to distance `H * l` is faster than the linear functional `q`
predicts, up to the error `1/j` per unit of length. -/
def fastCrossing (q : ℚ × ℚ) (j H l : ℕ) (w : Bond → ℚ) : Bool :=
  decide (∃ x ∈ window 0 l, ∃ y ∈ window H l, size (y - x) = H * l ∧
    ∃ r ∈ paths (window H l) x y, (r.map w).sum ≤
      q.1 * (y - x).1 + q.2 * (y - x).2 + 1 / (j : ℚ) * (H * l : ℕ))

def fastProbability (c : Counts n) (q : ℚ × ℚ) (j H l : ℕ) : ℚ :=
  let S := (window H l ×ˢ window H l).image fun p => s(p.1, p.2)
  expectation c S fun s => if fastCrossing q j H l (extend S s) then 1 else 0

/-- The bound for the probability of a fast crossing that excludes fast paths at large scales. -/
def crossingBound (q : ℚ × ℚ) (H j : ℕ) : ℚ :=
  ((4 * (((2 * H + 3) ^ 2 : ℕ) : ℚ))⁻¹) ^
    ⌈2 * (|q.1| + |q.2| + 1 / (j : ℚ)) * ((2 * H + 3 : ℕ) ^ 2 : ℕ) / (1 / (j : ℚ))⌉₊

/-- The parameters `1, …, n` of the lower bounds. -/
def stages (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- Some choice of the parameters `j`, `H`, `l` certifies the functional `q`. -/
def passes (c : Counts n) (q : ℚ × ℚ) : Bool :=
  decide (∃ j ∈ stages n, ∃ H ∈ stages n, ∃ l ∈ stages n, H * l ≤ n ∧
    4 * (|q.1| + |q.2|) ≤ 1 / (j : ℚ) * H ∧ fastProbability c q j H l < crossingBound q H j)

/-- The linear functionals certified at level `n` as lower bounds for the time constant. -/
def certified (c : Counts n) : Finset (ℚ × ℚ) :=
  let Q := ((Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2)) ×ˢ stages n).image
    fun p => (p.1 : ℚ) / p.2
  (Q ×ˢ Q).filter fun q => q ≠ 0 ∧ q.1.den ≤ n ∧ q.2.den ≤ n ∧ |q.1| + |q.2| ≤ 1458 ∧
    4 * (|q.1| + |q.2|) ≤ n ∧ passes c q

/-- The lower bound at a grid point: the largest value of a certified functional, or zero. -/
def lower (c : Counts n) (p : Grid n) : ℚ :=
  (insert 0 (certified c)).sup' (Finset.insert_nonempty _ _) fun q =>
    q.1 * ((p.1.1.val : ℚ) / n) + q.2 * ((p.1.2.val : ℚ) / n)

/-! ### The tests: linear forms

For a law of level `n` with bounds `L ≤ U`, the vectors below are `a - b` for the vertices
`(a, b)` of the polytope `a, b ≥ 0`, `∑ v, (a v + b v) ≤ n`, `∑ v, (U v * a v - L v * b v) ≤ 1`.
A coordinate of `a` or `b` is given by a pair in `Bool × Grid n`, with `true` for `a`. -/

/-- `n` times the coefficient in the second constraint, minus one. -/
def slope (c : Counts n) (i : Bool × Grid n) : ℚ :=
  n * (if i.1 then upper c i.2 else -lower c i.2) - 1

/-- The contribution of the coordinate `i` with the value `a` to the vector `a - b`. -/
def spike (i : Bool × Grid n) (a : ℚ) (v : Grid n) : ℚ :=
  if v = i.2 then (if i.1 then a else -a) else 0

/-- The vertex zero, the vertices with one positive coordinate and those with two. Index pairs
that give no vertex with two positive coordinates contribute zero. -/
def testForm (c : Counts n) : Option ((Bool × Grid n) × Option (Bool × Grid n)) → Grid n → ℚ
  | none => fun _ => 0
  | some (i, none) => spike i (if 0 < slope c i then n / (slope c i + 1) else n)
  | some (i, some j) =>
    let w := slope c i
    let v := slope c j
    if 0 < w ∧ v < 0 then
      fun x => spike i (n * (-v) / (w - v)) x + spike j (n * w / (w - v)) x
    else fun _ => 0

/-- The largest `a ≥ 0` for which `a • v` belongs to `K`. -/
def radius (K : Set Plane) (v : Plane) : ℝ := sSup {a : ℝ | 0 ≤ a ∧ a • v ∈ K}

/-- The value of a linear form at the reciprocal radii of `K`. -/
def evaluate (K : Set Plane) (z : Grid n → ℚ) : ℝ :=
  ∑ v, (z v : ℝ) / radius K ((v.1.1.val : ℝ) / n, (v.1.2.val : ℝ) / n)

/-- The test of level `k + 1`: the minimum over the laws of that level of the maximum of the linear
forms at the reciprocal radii of `K`. -/
def test (K : Set Plane) (k : ℕ) : ℝ :=
  ⨅ c : levelLaws (k + 1), ⨆ t, evaluate K (testForm c.val t)

/-! ### Prescribed radii -/

/-- The points with `ℓ¹` norm one between the diagonal (`s = 0`) and the horizontal axis
(`s = 1`). They represent all directions up to the symmetries of the lattice. -/
def sectorPoint (s : ℝ) : Plane := ((1 + s) / 2, (1 - s) / 2)

/-- The law is concentrated on a set of at most `k` points. -/
def AtMostPoints (ν : ProbabilityMeasure ℝ≥0) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ≥0, S.card ≤ k ∧ ∀ᵐ t ∂(ν : Measure ℝ≥0), t ∈ S

/-- The law has a smooth density on the real line with support in `[1, 1 + ε]`. -/
def HasSmoothDensity (ν : ProbabilityMeasure ℝ≥0) (ε : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧ tsupport g ⊆ Icc 1 (1 + ε) ∧
    (ν : Measure ℝ≥0).map NNReal.toReal = volume.withDensity fun x => ENNReal.ofReal (g x)

variable {d : ℕ}

/-- The law `ν` has a limit shape whose gauge, the reciprocal radius, is `y i` at `S i`. -/
def Realizes (ν : ProbabilityMeasure ℝ≥0) (S y : Fin d → ℝ) : Prop :=
  ∃ K, IsLimitShape ν K ∧ ∀ i, gauge K (sectorPoint (S i)) = y i

/-- The gauge values realized by admissible laws on at most `k` points. -/
def radialData (k : ℕ) (S : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | ∃ ν, AtMostPoints ν k ∧ Realizes ν S y}

/-! ### The results -/

/-- **The shape theorem.** Every admissible law has exactly one compact limit shape. It is convex
and contains the origin in its interior. -/
theorem limitShape_existsUnique {ν : ProbabilityMeasure ℝ≥0} (hν : Admissible ν) :
    ∃ K, IsLimitShape ν K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ ∀ K', IsLimitShape ν K' → K' = K :=
  sorry

/-- **The radial criterion.** A compact convex set is the limit shape of some admissible law
exactly when the origin is an interior point and the tests are bounded. -/
theorem radial_criterion {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν, IsLimitShape ν K) ↔ 0 ∈ interior K ∧ BddAbove (range (test K)) :=
  sorry

/-- **The least moment.** If the tests are bounded, they converge to their supremum, which is the
least moment scale of a law with limit shape `K`. Otherwise they tend to infinity. -/
theorem optimal_moment {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : 0 ∈ interior K) :
    (BddAbove (range (test K)) → IsLeast (momentScales K) (⨆ k, test K k) ∧
      Tendsto (test K) atTop (𝓝 (⨆ k, test K k))) ∧
    (¬BddAbove (range (test K)) → momentScales K = ∅ ∧ Tendsto (test K) atTop atTop) :=
  sorry

/-- Every linear form in the tests has at most two nonzero coefficients. -/
theorem tests_sparse (c : Counts n) (t) :
    (Finset.univ.filter fun v => testForm c t v ≠ 0).card ≤ 2 :=
  sorry

/-- **The dimension of the radial data.** For `d` distinct directions in the sector, the gauge
values realized by laws on at most `k` points form a set of Hausdorff dimension
`min d (2k - 1)`. -/
theorem radial_dimension {k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) :
    dimH (radialData k S) = min (d : ℝ≥0∞) ((2 * k - 1 : ℕ) : ℝ≥0∞) :=
  sorry

/-- **Independent radii.** For `d ≤ 2k - 1` distinct directions and `ε > 0` there is a box with
nonempty interior in which all gauge values are realized both by a law on at most `k` points of
`[1, 1 + ε]` and by a law with a smooth density supported in `[1, 1 + ε]`. -/
theorem radial_box {k : ℕ} (hk : 0 < k) {S : Fin d → ℝ} (hS : ∀ i, S i ∈ Icc (0 : ℝ) 1)
    (hi : Function.Injective S) (hd : d ≤ 2 * k - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ ∀ y ∈ Icc a b,
      (∃ ν, AtMostPoints ν k ∧ (∀ᵐ t : ℝ≥0 ∂(ν : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
        Realizes ν S y) ∧
      ∃ ν, HasSmoothDensity ν ε ∧ Realizes ν S y :=
  sorry

/-- **Infinite interpolation.** Let `1 ≥ s 0 > s 1 > ⋯` tend to `r ≥ 0` and let `ε > 0`. There are
closed intervals of positive length in `(1, 1 + ε)` such that any choice of values `y j` in them is
the sequence of gauge values at the directions `s j` of one limit shape. The gauge is one exactly
at the directions from `0` to `r`. The law is supported in `[1, 1 + ε]` and depends continuously on
`y`, and the shapes form a closed copy of the product of the intervals, a Hilbert cube. -/
theorem infinite_interpolation {s : ℕ → ℝ} {r ε : ℝ} (hs : s 0 ≤ 1) (ha : StrictAnti s)
    (hr : Tendsto s atTop (𝓝 r)) (h0 : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1 + ε) ∧
      ∃ (ν : (∀ j, Icc (lo j) (hi j)) → ProbabilityMeasure ℝ≥0)
        (K : (∀ j, Icc (lo j) (hi j)) → NonemptyCompacts Plane),
        Continuous ν ∧ IsClosedEmbedding K ∧ ∀ y, IsLimitShape (ν y) (K y) ∧
          (∀ᵐ t : ℝ≥0 ∂(ν y : Measure ℝ≥0), (t : ℝ) ∈ Icc 1 (1 + ε)) ∧
          (∀ j, gauge (K y : Set Plane) (sectorPoint (s j)) = y j) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, gauge (K y : Set Plane) (sectorPoint t) = 1 ↔ t ≤ r :=
  sorry

/-- **A shape that needs infinite support.** Some law concentrated on rational numbers in `[1, 2]`
has a limit shape `K` such that, for every finitely supported law, admissible or not, the rescaled
sets almost surely do not converge to `K`. -/
theorem infinite_support :
    ∃ (ν : ProbabilityMeasure ℝ≥0) (K : Set Plane), IsLimitShape ν K ∧
      (∀ᵐ t ∂(ν : Measure ℝ≥0), t ∈ Icc (1 : ℝ≥0) 2 ∧ ∃ q : ℚ, (q : ℝ) = t) ∧
      ∀ (μ : ProbabilityMeasure ℝ≥0) (k : ℕ), AtMostPoints μ k →
        ∀ᵐ w ∂environment μ, ¬ConvergesTo w K :=
  sorry

end FirstPassageShapes

# Problem 326, §4.3 · Polar approximation and its rational evaluation

The zero-based Lean index `k` is level $n=k+1$ of the manuscript.
`errorRat k` is its computable $\eta_n$. The namespace is
`ProofAtlas.FPP.Lattice`, with the executable polygon operations in
`PolyEval`.

For an input polygon $K=\operatorname{conv}(S)$ with rational finite $S$,
$0\in\operatorname{int}K$, and rational $r>0$, the two evaluation theorems
give the following guarantees.

* `distanceRat_eq` identifies the rational number `distanceRat S r k` with
  the finite minimum on the right of (4.3). `distanceRat_error` bounds its
  error from the exact infimum over the budget class by $r\eta_n$.
* `estimate_spec` gives strict absolute error less than a requested rational
  $\varepsilon>0$ for `estimate S r ε hr hε`. The last two arguments prove
  positivity. The search stops at the first level with
  $\eta_n<\varepsilon/r$.

The interior hypothesis enters the correctness proofs through boundedness
of the polar. The computation itself takes no geometric oracle. The budget
class includes the singleton origin and all polars of admissible laws with
the stated moment bound. There is no realizability assumption on $K$.

## Paper-to-Lean mapping

| Argument | Module and declarations |
| --- | --- |
| Representation of the one-norm by the coordinate map $(x,y)\mapsto(x+y,x-y)$ and separation from a one-norm ball | [Polar](../ProofAtlas/FPP/Polar.lean) · `rotate_dist`, `d₁`, `near_of_support` |
| The polar of the unit sublevel set of a seminorm, zero seminorm case and exact support in all directions | [PolarSupport](../ProofAtlas/FPP/PolarSupport.lean) · `seminormPolar_eq`, `seminormPolar_zero`, `seminormPolar_attains`, `seminormPolar_support`, `timePolar_support` |
| Hausdorff distance as the supremum of absolute support differences on the sup-norm unit sphere | [PolarSupport](../ProofAtlas/FPP/PolarSupport.lean) · `d₁_eq_support`, `d₁_seminormPolars`, `polygon_distance_eq` |
| Inscribed polygon approximation for every law and the converse for every listed polygon | [PolarSupport](../ProofAtlas/FPP/PolarSupport.lean) · `polygon_inside`, `exists_polygon_inside`, `listed_polygon_inside` |
| Scaling the whole budget class, including the degenerate row, and inequality (4.3) | [PolarDistance](../ProofAtlas/FPP/PolarDistance.lean) · `polar_of_scale`, `budgetPolars_eq`, `polar_distance_bound` |
| Construction of the polar of the input polygon by feasible pairwise intersections | [PolarVertices](../ProofAtlas/FPP/PolarVertices.lean) · `polarCross`, `polarVertices`, `polarVertices_eq` |
| Rational subdivision of a side at all possible envelope changes | [CutLines](../ProofAtlas/FPP/CutLines.lean) · `cuts`, `envelope` |
| Four sides and each directed support difference | [SquareSupport](../ProofAtlas/FPP/SquareSupport.lean) · `exists_side`, `max_vertex`, `sideGap`, `direct_le` |
| Rational one-norm Hausdorff distance between nonempty polygons | [PolygonMetric](../ProofAtlas/FPP/PolygonMetric.lean) · `metricRat`, `metricRat_eq` |
| Scaling rational certified points, adjoining the origin and minimizing over all rows | [PolarEval](../ProofAtlas/FPP/PolarEval.lean) · `scaledRow_eq`, `distanceRat_eq`, `distanceRat_error`, `estimate_spec` |

## Proof details

For arbitrary seminorms the support identity extends the linear functional
on the span of the queried direction using Hahn–Banach. The origin is
handled separately. The Hausdorff identity uses compact nonempty convex
sets and allows segments and points. For one direction of the identity,
test a maximizing point against points within Hausdorff distance plus an
arbitrarily small slack. For the converse, the support inequalities exclude
strict separation from the closed one-norm ball. The finite row inclusion
uses the lower certificate inequality for all directions. The upper
inequality and the uniform bound on the gap control the distance on the
entire square. Each law has a covering row, and each row covers its own
law.

For a rational input the polar constraints need only be tested on the
listed points. An extreme point has two linearly independent active
constraints, since otherwise it can be moved slightly in both signs of a
common tangent direction. Compactness and the convex hull theorem for
extreme points prove that the computed finite points generate the polar.
The formula for the intersection of parallel constraints can produce a
redundant origin under Lean's division convention. Feasibility is checked
and the origin is always permitted.

On each side of the square, the support of a polygon is the maximum of
finitely many affine functions. For each vertex of the first polygon,
subtract the upper envelope of the second and maximize at the endpoints or
pairwise line intersections of the second polygon. Reverse the roles and
take the maximum. Extra cuts for parallel lines are harmless. The argument
works even when the scaled row contains only the origin. The enumeration
equivalence `Rounding.rowEquiv` transfers the finite minimum to all rows,
and `firstLevel_spec` supplies the requested precision.

## Reproduction

Run these commands from the Lean project directory.

```sh
lake build ProofAtlas.FPP.PolarSupport ProofAtlas.FPP.PolarEval
lake env lean verification/PolarExamples.lean
```

The two executable guards run the complete first level. They return 1
for the unit square and 2 for the unit diamond at budget 1, since every
first-level listed polygon is the singleton origin. These small checks
exercise the rational computation. The termination and error theorems
cover every positive target precision. Later levels require very large
enumerations and these checks make no runtime claim for them.

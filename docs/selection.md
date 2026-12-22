# Selecting a realizing edge law for problem 326

For [§5.1](../fpp-shapes.tex), the declarations are in
`ProofAtlas.FPP.Lattice` and its namespace `Selection`. Assume K is
compact, convex, contains zero in its interior and has bounded values
`phi K`. The definition `recoveredLaw K` uses K alone. The theorem
[`recoveredLaw_spec`](../ProofAtlas/FPP/Selection.lean) proves that
this law is admissible, its almost-sure limit shape is K and it attains
the minimum possible four-sample moment scale.

The selection uses infinite occurrence. It gives no finite stopping
time for recovering a law. The finite-level tests in the radial
criterion still have executable generators.

## Theorem map

| Step | Lean source | Result |
| --- | --- | --- |
| Minimizing row | [SelectRow](../ProofAtlas/FPP/SelectRow.lean) · `Selection.probabilities_injective`, `score_row`, `lex_first`, `lex_unique` | The finite list of probabilities in increasing order of the atom grid determines the row. Among rows attaining the test value there is a unique least such list in lexicographic order. |
| Smallest scale | [SelectRow](../ProofAtlas/FPP/SelectRow.lean) · `Selection.optimal_eq`, `factor_least`, `factor_bounds`, `approach`, `selectedLaw` | The scale is the least minimizer of the original primal objective for that row. The scaled law satisfies the error estimate (5.4) simultaneously at all grid points. |
| Weak compactness | [SelectLimit](../ProofAtlas/FPP/SelectLimit.lean) · `Selection.scaled_continuous`, `profile_limit`, `optimal_scaled`, `selectedLaw_tight`, `selectedLaw_optimal` | The normalized law and its scale range in a compact product. Dilation is continuous by taking a product with the Dirac mass at the scale and pushing forward by multiplication. Every subsequence of the scaled laws has a further subsequence converging to an optimal realizing law. |
| Moment uniqueness | [CompactifiedMoments](../ProofAtlas/FPP/CompactifiedMoments.lean) · `Selection.moment_mem`, `moment_continuous`, `moment_injective` | The bounded moments of t/(1+t) belong to [0,1], are continuous in the weak topology and together determine the law. |
| Dyadic search | [DyadicSelection](../ProofAtlas/FPP/DyadicSelection.lean) · `Selection.firstBox_le`, `next_spec`, `index_strict`, `box_index`, `moment_cauchy`, `unique_subseq` | Take the first infinitely occupied box among the retained indices and the least new index above the previous one. Each fixed moment is Cauchy, and all weakly converging subsequences have the same limit. |
| Weak recovery | [Selection](../ProofAtlas/FPP/Selection.lean) · `selectedLaw_cluster`, `recoveryIndex_strict`, `recoveredLaw_spec` | The full sequence of minimizing laws has only optimal cluster points. The particular dyadic subsequence converges to the stated law. |

Lean row index k denotes manuscript level k+1. Moment index i denotes
order i+1. At stage j ≥ 1 the box has j coordinates. Each coordinate x
has digit min(⌊2ʲx⌋, 2ʲ−1), so 1 belongs to the last interval.
At each stage the infinite pigeonhole principle applies inside the
previously retained set. The digit estimates ensure that all later
selected values of each of the first j moments differ by at most 2⁻ʲ.

The weak limits exist on the original half-line by compactness of the
scaled family. To identify them, the bounded continuous functions
obtained by evaluating real polynomials at t/(1+t) form an algebra
separating points. Equality of all positive moments gives equality
of integrals on that algebra by polynomial induction, using total mass
one for the constant term. Mathlib's finite-measure extensionality
theorem then identifies the laws on the half-line. Finally, every
subsequence of the prescribed indices has a further subsequence
converging to the same weak limit. This proves convergence along all
the prescribed indices.

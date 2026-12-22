# Verification notes for radial tests and interpolation

Wentao Li and ChatGPT (OpenAI) · December 11, 2026 · Version 2

[Paper](fpp-shapes.pdf) · [TeX](fpp-shapes.tex) · [Coefficient generator](radial.py) · [Radial checks](check.py) · [Geometry checks](geometry.py) · [Run log](check.txt)

## What the draft attempts

[ProofAtlas, December 5 edition, rank 326](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) lists *Realizable Limit Shapes in Two-Dimensional First-Passage Percolation* as open. Its exact target reads

> In nearest-neighbour first-passage percolation on Z^2, let edge weights be i.i.d. with Borel probability law nu on [0,infinity), nu({0}) < p_c(2), and E[min(t_1,t_2,t_3,t_4)^2] < infinity for four independent weights of law nu. Characterize exactly the compact convex sets B_nu that occur as deterministic limit shapes as nu varies over this class.

The mathematical source is [Auffinger, Damron and Hanson, question (2.12), p. 21](https://arxiv.org/pdf/1511.03262v2#page=21). Their survey discusses general dimension. The draft takes the planar target above. Question 5 on the same page asks specifically about the cube. This draft leaves the square question undecided.

The proposed answer is an exact characterization by countably many finite geometric tests. Each test uses the proposed body's radial measurements and a universal, effectively generated table of rational coefficients. The tables use finite product probabilities and finite graph distances. Their generation never invokes an infinite-volume time constant, an oracle for realizability, or a classification of any other proposed shape.

Theorem 1.1 asserts both implications for the entire class above. A reader looking for a short list of geometric features such as strict convexity or a decision procedure for explicit polygons will find neither here. Whether an infinite criterion meets the intended geometric ambition of the open problem is a separate issue from the correctness of the equivalence.

## What changed in the second version

The first version contained the radial test. Sections 6–8 now give separate geometric theorems. They do not use the exact equivalence in Theorem 1.1 as an assumption. The effective parts use the finite bounds in Sections 2–4. Page 16 gives explicit intervals of possible data for a two-point law and for a smooth law.

* Theorem 1.2 determines the Hausdorff dimension of the possible data in any finite list of inequivalent directions. For example, the two-point family fills a box in three coordinates but has volume zero in four.
* Theorem 1.3 prescribes values in countably many intervals along any strictly decreasing sequence of direction parameters. This is a product of intervals of positive, generally very small lengths. It does not allow arbitrary profiles on a dense set.
* Theorem 1.4 constructs a computable shape with no finite-law representation. Corollary 8.1 separately shows that on any preassigned finite list of directions, a finite-law shape and a shape requiring infinite support can coincide exactly.
* These results distinguish the number of possible values of an individual edge time from the geometry of the whole growth shape. Excluding all finitely supported laws for a body still allows a body to occur. The example in Theorem 1.4 is realizable.

## Proof audit

| Check | Where to inspect | Reason it matters |
| --- | --- | --- |
| Moment assumption | pp. 3–4, (2.3)–(2.4) | The mean of a single edge time can be infinite. Four edge-disjoint detours give a uniform second moment for a short trip. The fourth power tail bound gives tightness of the laws. |
| Finite coverage | p. 4, Lemma 2.1 and (2.7) | Rounding down and rounding the CDF up preserve stochastic order. The upper error pays for the exceptional edges using the moment of the original trip. The same row works in every direction. |
| Long paths with returns | pp. 5–6, Lemma 3.1 and Figure 1 | Last visits select disjoint pieces of the original walk. Omitted excursions cost at least zero and contribute bounded displacement at the joins. Independence is used only for distinct cells within one color. The counting bound is simultaneous over all relevant paths. |
| Availability of lower certificates | p. 6, Lemma 3.2 | Hold the aspect ratio fixed before increasing the cell size. The origin shape theorem controls every start and finish in the required region. A closed bad event and strict probability comparison permit atoms. |
| Varying laws | p. 7, Theorem 4.1 | Each subsequence has a convergent further subsequence. A fixed box supplies the upper bound in the limit. A fixed interior support certificate supplies the lower bound. At critical and supercritical zero mass, the zero lower vector suffices. |
| Quantitative consequences | pp. 7–8, (4.3)–(4.5) | The gap is computed from finite data. It controls approximation of the normalized polar family, a common window for expected passage times, and sensitivity to perturbing the law. Only the first of these uses polar duality. |
| Two entries per form | pp. 8–9, (5.1)–(5.2) | The dual linear program has two constraints beyond nonnegativity. A vertex cannot have more than two positive coordinates. All rows and all directions still have to be considered in the specified min–max order. |
| Realization and attainment | p. 9, (5.3)–(5.4) | Bounded test values bound the scales. The error tends to zero on a dense sequence of grids. A common weak limit realizes the whole gauge. Strict positivity of the target excludes degenerate critical limits, and lower semicontinuity suffices for attainment. |

The infinite-occurrence choice in Section 5.1 specifies one realizing law. It has no claimed computable stopping rule. For a fixed rational moment budget and a rational polygon, (4.3) gives a terminating approximation of the distance from the polar to the budgeted family with the zero body adjoined. Deciding equality to zero is a stronger demand.

## Audit of the interpolation and separation arguments

| Check | Location | Potential failure addressed |
| --- | --- | --- |
| Upper dimension bound | p. 10, Lemma 6.1 | Continuous maps can fill higher-dimensional sets. A Lipschitz estimate on countably many parameter sets is essential. The length bound is uniform on each such set by domination by the same subcritical zero-edge model. In the coupling, only the first labeling can be used to choose the path. |
| Sharp lower dimension bound | pp. 10–12, (6.1)–(6.4) | A quantile jump gives two controls. Changing its threshold changes contact at the even sample. Its height controls the preceding odd sample, always outside that cone. Earlier jumps give contact at both, the entire later tail costs less than the reserved margins, and the last coordinate is the shift. |
| Smoothing | pp. 12 and 16 | Merely approximating an atomic law gives approximate agreement. Here each face has a uniform strict margin. Smoothing the entire parameter family preserves the signs, and a second fixed point gives exact agreement in all requested coordinates. |
| Infinite prescription | pp. 12–13, Lemma 7.1 and (7.2)–(7.3) | The small-height derivative is independent of the positive prefix by comparison in both directions. Its size can depend on the coordinate. Uniform smallness alone would not control the inverse. Concavity on the enlarged cube gives the slope bound on the smaller cube. Completeness uses the sup metric and compactness uses the product topology. |
| Finite observations | p. 14, Corollary 8.1 | Truncation alone need not preserve the first measurements. One re-solves the contraction for that finite prefix. For each block of length 2k, the compact image of at most k atoms in [0,k] has empty interior, leaving a closed target box of positive side lengths. |
| Effective exclusion | pp. 14–15, Sections 8.2–8.4 | Both atom count and maximum cost increase with the stage. The rejected compact image includes arbitrary real parameters, not just rational ones. Rational competitors provide nets. Only the witness under construction is restricted to rational stages. The algorithm searches for strictly positive distance, never equality. Its movement budget prevents subsequent stages from undoing any separation. |
| Explicit example | p. 16, Section 9.1 | The six strict bounds use an oriented path comparison at high opening probability and two entropy estimates. The fine-edge flags assigned to different coarse uses are independent even when the fine paths overlap. The count is for candidate paths, and the lower-tail estimate is only applied to simple paths. |

## Reproduction

Use Python 3.10 or newer with assertions enabled. All arithmetic in the checks is exact. The PDF build uses pdfLaTeX with AMS, Latin Modern, geometry, mathtools, TikZ, microtype and hyperref. From the extracted directory run

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
python3 -B geometry.py
python3 -B radial.py
sh build.sh
```

Only the first level was fully enumerated. It checks the initialization and the two example gauges on page 18. Generating later levels directly is extraordinarily expensive. A truncated list of rows cannot establish failure of the test.

The remaining checks exercise components separately. They compare primal and dual costs in 2,700 rational interval systems, enumerate every eight-step walk from the origin, enumerate assignments on a twelve-edge graph, check the nonconstant law of Section 9.4, check one-sided rounding on 160 inputs and verify the constants in the two-point example. These checks do not establish the limiting statements. For the general argument, see [the paper](fpp-shapes.pdf), the [formal statement](ProofAtlas/FPP/Occurrence.lean#L37) and the [paper-to-Lean guide](docs/326.md).

The second script checks the exact circuit sum, the two-flag constants, the entropy and smoothing margins of the explicit box, 441 pairs of label laws for maximal coupling, 15 finite coarse-grid examples, and the interval reservations for 32 synthetic sets of positive constants. The general inverse search and infinite diagonal construction have not been run. Their termination at each required precision is a mathematical claim in the draft.

## Literature and scope

* [Auffinger, Damron and Hanson](https://arxiv.org/pdf/1511.03262v2) give the subadditive limit, the phase criterion and the shape theorem in Theorems 2.1, 2.5, 2.6 and 2.16 and (2.4). See their Remark 2.23 and [Häggström and Meester](https://doi.org/10.1214/aop/1176987792) for stationary ergodic environments.
* [Cox and Kesten](https://doi.org/10.2307/3213056) and [Garet, Marchand, Procaccia and Théret, Theorem 1.2](https://arxiv.org/pdf/1512.00742v2#page=3) already give qualitative continuity results. Compactness of the normalized image follows from known continuity and tightness. The point to check for novelty here is the finite lower certificate and its use in an effective uniform approximation of that image.
* [Bates, Theorem 2.1](https://arxiv.org/abs/2006.12580v3) gives a variational description of the forward time constant for a given direction. [Alm and Parviainen](https://doi.org/10.1017/S0963548302005266) study bounds on the time constant. [Hassler](https://arxiv.org/abs/2411.13030v2) studies a model where vertical times are deterministic and horizontal times may be random.
* [Kesten, Proposition 5.8](https://doi.org/10.1007/BFb0074919) is the long-path estimate. Compare the explicit restatement after (4.2) in [Auffinger, Damron and Hanson](https://arxiv.org/pdf/1511.03262v2). It requires mass at zero strictly below the bond threshold.
* [Damron and Hochman, Theorem 2.2 and Section 3](https://arxiv.org/pdf/1009.2523v3#page=5) state the exact contact theorem and use successive splits of the minimum atom. They already give nonpolygonal examples and discuss contact of infinite order. The new questions here concern exact simultaneous interpolation, the sharp dimension for finite-support families and excluding all finite representations. See also [Marchand](https://doi.org/10.1214/aoap/1031863179), [Durrett](https://doi.org/10.1214/aop/1176993140) and [Auffinger and Damron](https://arxiv.org/abs/1105.4172v2).
* Searches of arXiv and Crossref on time constants, the inverse limit-shape question, support size, interpolation, shape spaces and computability did not turn up the same results. This is a limited search. No claim of priority, community acceptance or change of status by ProofAtlas is made.

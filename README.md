# Radial tests and interpolation for planar first-passage shapes

**Wentao Li and ChatGPT (OpenAI)** · Research draft · Version 2 · December 11, 2026

[Paper (18 pages)](fpp-shapes.pdf) · [Main theorem in Lean](ProofAtlas/FPP/Occurrence.lean#L37) · [Paper-to-Lean guide](docs/326.md) · [LaTeX](fpp-shapes.tex) · [BibTeX](citation.bib)

Give every edge of the square lattice an independent travel time drawn from the same distribution. As the reachable region grows, its rescaled boundary approaches a deterministic shape. [Auffinger, Damron and Hanson, question (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21) ask which shapes can occur.

**The radial criterion.** A compact convex set $K$ occurs as an almost sure limit shape exactly when the origin lies in its interior and its radial test values stay bounded. Each test uses finitely many reciprocal radii. Its coefficients can be generated before $K$ is known.

The edge times are nonnegative. The mass at zero must be below the bond percolation threshold, and the minimum of four independent samples must have finite second moment. The criterion uses infinitely many tests. Whether a square occurs remains a separate question.

## Reading the paper

| Question | Where to look |
| --- | --- |
| Why does passing all tests give one distribution that realizes the entire shape? | [Theorem 1.1](fpp-shapes.pdf#page=1) and [the compactness argument](fpp-shapes.pdf#page=9) |
| How many radii can vary independently when each edge takes one of $k$ values? | [Theorem 1.2](fpp-shapes.pdf#page=2) gives the sharp count $2k-1$. [Page 16](fpp-shapes.pdf#page=16) works out three directions for a two-point law. |
| Can one prescribe measurements along infinitely many directions? | [Section 7](fpp-shapes.pdf#page=12) constructs intervals along a sequence of directions and solves for all the measurements simultaneously. |
| Can finite observations tell whether the shape requires infinitely many edge times? | [Corollary 8.1](fpp-shapes.pdf#page=14) gives two shapes that agree on any preassigned finite list of directions but differ in whether a finite law can realize them. |

## Follow the Lean proof

- [Generate the tests](ProofAtlas/FPP/Generator.lean#L26) from the level alone and [compare them with the analytic criterion](ProofAtlas/FPP/Generator.lean#L96).
- [Recover a realizing law](docs/selection.md) and [pass from directional limits to the random growth region](docs/almostsure.md).
- Trace the arguments for [finite-dimensional interpolation](docs/finite-dimension.md), [countable interpolation](docs/interpolation.md) and [a shape requiring infinite support](docs/infinite-support.md).

Run from this repository’s root with [elan](https://github.com/leanprover/elan), Git and Python 3. The full verification uses Linux with bubblewrap enabled.

```sh
lake exe cache get
lake build
./verification/verify.sh
```

[Challenge.lean](Challenge.lean) states the eight compared theorems using only Mathlib. The [verification guide](docs/verification.md) covers the 200 proof modules, the comparison with these statements and the kernel replay. The [statement map](formalization.yaml) links the paper to named declarations.

## Reproduce the paper

The [finite calculations](verification.md) use Python 3.10 or newer with the standard library. The [coefficient generator](radial.py) includes a complete first-level example. The script runs the [radial checks](check.py) and [geometric calculations](geometry.py) and compares their output with the [recorded run](check.txt).

```sh
./verification/check_sources.sh
sh build.sh
```

The PDF build uses [Debian 13 and TeX Live](https://github.com/VictorLiwentao/math/blob/main/.github/workflows/research-release.yml) with a fixed timestamp. The title page gives the manuscript date.

The [original repository](https://github.com/VictorLiwentao/fpp-limit-shapes/tree/912139b0eec60475cbcad86ec3563b0e3517da30) contains the same version 2 paper. The [Lean development](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/4d6b603af1311d59b90d7179bacdc96087a5352c/lean/ProofAtlas/FPP) used OpenAI Codex. The statements in `Challenge.lean` and the modules that connect them to the library were written with Claude Code. Please cite the paper and include the commit when referring to the formalization.

## License

The code and the paper are available under the [Apache License 2.0](LICENSE).

[More manuscripts by Wentao Li](https://github.com/VictorLiwentao/math/blob/main/docs/manuscripts.md#expositions-and-research-notes)

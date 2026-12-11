# Radial tests and interpolation for planar first-passage shapes

**Wentao Li and ChatGPT (OpenAI)** · Research draft · Version 2 · December 11, 2026

[Read the paper (18 pages)](fpp-shapes.pdf) · [LaTeX](fpp-shapes.tex) · [Proof and verification notes](verification.md) · [BibTeX](citation.bib)

Give every edge of the square lattice an independent travel time drawn from the same distribution. As the reachable region grows, its rescaled boundary approaches a deterministic shape. [Auffinger, Damron and Hanson, question (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21) ask which shapes can occur.

The draft proposes a necessary and sufficient condition for the planar problem. Each test uses finitely many reciprocal radii. The coefficients can be generated before the proposed shape is known. The condition is that the sequence of test values stays bounded.

## Reading the paper

| Question | Where to look |
| --- | --- |
| Why does passing all tests give one distribution that realizes the entire shape? | [Theorem 1.1](fpp-shapes.pdf#page=1) and [the compactness argument](fpp-shapes.pdf#page=9) |
| How many radii can vary independently when each edge takes one of $k$ values? | [Theorem 1.2](fpp-shapes.pdf#page=2) gives the sharp count $2k-1$. [Page 16](fpp-shapes.pdf#page=16) works out three directions for a two-point law. |
| Can one prescribe measurements along infinitely many directions? | [Section 7](fpp-shapes.pdf#page=12) constructs intervals along a sequence of directions and solves for all the measurements simultaneously. |
| Can finite observations tell whether the shape requires infinitely many edge times? | [Corollary 8.1](fpp-shapes.pdf#page=14) gives two shapes that agree on any preassigned finite list of directions but differ in whether a finite law can realize them. |

The characterization uses infinitely many tests. It leaves open the separate question of whether a square occurs. The general proofs are written arguments. The Python checks cover finite calculations, and this version has no Lean formalization.

## Reproduce the checks

From this folder, run the following with Python 3.10 or newer. No third-party Python packages are required.

~~~sh
python3 -B verify.py
~~~

The script runs [the radial tests](check.py) and [the geometric calculations](geometry.py) and compares their output with [the recorded run](check.txt). The [coefficient generator](radial.py) includes a complete first-level example.

To rebuild the PDF, use the [Debian 13 TeX environment](https://github.com/VictorLiwentao/math/blob/main/.github/workflows/research-release.yml) and run

~~~sh
sh build.sh
sha256sum -c SHA256SUMS
~~~

The build uses the archive’s fixed timestamp for reproducibility. The title page gives the manuscript date.

[More manuscripts by Wentao Li](https://github.com/VictorLiwentao/math/blob/main/docs/manuscripts.md#expositions-and-research-notes)

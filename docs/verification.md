# Verifying the Lean proof

[Paper-to-Lean guide](326.md) · [Compared statements](../Challenge.lean) · [Proofs](../Solution.lean) · [Formalization record](../formalization.yaml)

The proof quantifies over compact convex subsets of the plane. It connects almost sure inclusions of the random growth region to boundedness over **all** levels of a generated family. Running the first level only exercises the generator.

## Build and replay

Use Linux with [elan](https://github.com/leanprover/elan), Git, Python 3, Bash and bubblewrap. Lake’s comparator requires permission to create a sandbox. Run from the repository root.

```sh
lake exe cache get
./verification/verify.sh
```

For compilation alone, run `lake build`. The [toolchain](../lean-toolchain) selects Lean 4.35.0. The [manifest](../lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all eight other dependencies. The cache command downloads prebuilt dependencies. This project builds its own proof modules from source.

| Step in [verify.sh](../verification/verify.sh) | What it checks |
| --- | --- |
| [Build and coverage](../verification/check_project.py) | Lake builds both entry points. The script checks all nine dependency revisions, tracked changes and inclusion of all 200 modules in [ProofAtlas.lean](../ProofAtlas.lean). |
| [Examples](../verification/Examples.lean) and [polar distances](../verification/PolarExamples.lean) | Lean evaluates concrete finite cases. |
| [Axiom audit](../verification/Audit.lean) | Lean prints the dependencies of the eight compared theorems. It then checks all declarations of the project modules, including private ones, and everything they use. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |
| [Lake comparator](../verification/compare.sh) | The [configuration](../comparator.json) lists the eight theorems of [Challenge.lean](../Challenge.lean). The comparator checks that the solution proves these statements with the same definitions. |
| [Checkpoints](../verification/Checkpoints.lean) | Lean checks 45 intermediate statements of the paper against the library. |
| Fresh replay | `lake env leanchecker --fresh Solution` replays the solution and its imports starting from an empty kernel environment. |

`Challenge.lean` imports only Mathlib. It contains the definitions and the statements without proofs. The module [Statement](../ProofAtlas/FPP/Statement.lean) repeats the definitions, and [Bridge](../ProofAtlas/FPP/Bridge.lean) proves that they agree with the definitions of the library. The [paper-to-Lean guide](326.md) explains the mathematical meaning of the library definitions.

## Source history

The 198 files in [ProofAtlas/FPP](../ProofAtlas/FPP/) other than `Statement.lean` and `Bridge.lean` are copied unchanged from [the shared Lean development](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/4d6b603af1311d59b90d7179bacdc96087a5352c/lean/ProofAtlas/FPP). The imports, checkpoints, example files, documentation and verification configuration are restricted to this paper. The namespace is preserved so that the same declaration names work in both trees. A checkout of the shared project is unnecessary.

## Check the paper files

With Python 3.10 or newer, run `./verification/check_sources.sh` to validate the [file manifest](../SHA256SUMS) and compare the Python output with the recorded calculations. See the [manuscript notes](../verification.md) for details.

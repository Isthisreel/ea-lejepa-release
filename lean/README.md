# Formal proofs accompanying EA-LeJEPA v1.1

This companion contains the complete EA-LeJEPA proof sources for Lean/Mathlib 4.28.0 and 4.35.0. Either directory is a standalone Lake project. Each includes its own dependency lockfile. An internet connection is needed to obtain Lean and the public dependencies on the first build.

The 4.28 project also includes the two December 7 integration modules from the [versioned Gist](https://gist.github.com/Isthisreel/91d64590e9738dc13801d9a2c2cb6c2a/c3a3647b5edcaa75a80defe1922584f75dd9f7f9). The complete EA-LeJEPA sources are in this archive. Lake obtains mathlib and the LeJEPA PR dependency from their public repositories.

## Find the proofs

| Statement in the paper | Declaration in namespace `EaLejepa` | File within either project |
|---|---|---|
| Gaussian Hermite completeness | `ae_eq_zero_of_hermiteCoeff_eq_zero` | `EaLejepa/HermiteCompleteness.lean` |
| Lemma 1 | `lemma1` | `EaLejepa/Lemma1Proof.lean` |
| Lemma 1, conditional-expectation form | `lemma1_condExp` | `EaLejepa/CondExp.lean` |
| Theorem 2 and exact-whitening corollary | `theorem2`, `theorem2_whitened` | `EaLejepa/Theorem2Proof.lean` |

### Gaussian correlation and degree-one recovery in LeJEPA PR 2 (Lean 4.28)

`HermiteBridge.lean` ties the degree weights to each output's squared Hermite coefficients. Degree-one support gives a linear map almost everywhere, with pointwise equality for continuous encoders. `HermiteMehler.lean` proves the convergent cross-moment series for the isotropic Gaussian coupling with `0 < ρ < 1`. Its declaration `HermiteBridge.identifiability_for_isotropicPair` supplies both `hcorr_eq` and `hlin` to the PR theorem, retaining continuity, optimal loss and the PR's norm hypothesis for the pointwise isometry conclusion. The PR formalization is pinned to [commit c0025e9](https://github.com/Zetetic-Dhruv/lejepa-identifiability/commit/c0025e9792f1a994b5f5f9c591180af6f413cefe).

## Build and check

Install elan (the Lean toolchain manager) and enter the chosen directory, e.g. `cd lean-4.35`. Run from that directory:

```sh
lake exe cache get
lake build
lake env lean audit/PrintAxioms.lean > fresh-axioms.log
python3 ../verify_axioms.py audit/PrintAxioms.lean fresh-axioms.log
lake env lean --run audit/RejeuModule.lean EaLejepa.Theorem2Proof
```

In `lean-4.28`, the default `lake build` includes both Gist files. For the combined axiom audit of the 44 paper declarations and eight integration declarations, run:

```sh
lake env lean audit/PrintReleaseAxioms.lean > fresh-release-axioms.log
python3 ../verify_axioms.py audit/PrintReleaseAxioms.lean fresh-release-axioms.log
```

The release's 4.28 output for these 52 declarations is bundled in `lean-4.28/evidence/release-axioms.log`. Each declaration uses only Lean's standard axioms. To check the bundled log, run `python3 ../verify_axioms.py audit/PrintReleaseAxioms.lean evidence/release-axioms.log` from `lean-4.28`. The fresh build compiled the 28 paper modules, the PR's `LeJEPA.Hermite` and the two Gist modules. Its commands and source and output hashes are in `lean-4.28/evidence/release-build.json`.

The `RejeuModule.lean` command above rechecks the module containing both forms of Theorem 2. The earlier axiom and kernel reports for the 44 paper declarations and 28 paper modules are in each directory's `evidence/`. The axiom report covers 44 declarations and lists only `propext`, `Classical.choice` and `Quot.sound`. The kernel reports cover 28 modules. They count 365 declaration occurrences across modules. The 4.28 audit identified 361 distinct names and rechecked four repeated generated equations.

## Which snapshot was checked?

- **Lean 4.28.0.** The 28 EA-LeJEPA source modules in this release are the library source bytes compiled again on 2 December 2026 using the native Windows compiler. The source is based on `e0e8f4a9aec4a24e761061ae1c8c57c0f9c55a04` plus the completeness patch. Axiom and kernel outputs from that run are supplied. Its memory-efficient replay can be repeated with `lake env lean --run audit/RejeuEconome.lean $(cat audit/build-order.txt)` in a POSIX shell.
- **Lean 4.35.0.** These are the November 25 Colab proof sources at `9e5aa4482249a970ce5d0f2e25fd61282465f1b9` plus the lockfile recorded at `1ae5ef8625491d64081356fe071c8dbc26341c6a`. The complete project is taken from the latter tree. Later local revisions edit proof comments and add a statement-comparison tool. This companion preserves the checked revision. The Colab axiom and kernel logs have been checked against the list of targets in these exact sources.
- The archived Comparator checks used five target names under both toolchains. On 4.35 the sandboxed attempt failed to mount proc; the successful run had sandboxing disabled. Both outputs are retained. On 4.28 the Colab invocation used the supplied one-line Comparator patch. Each directory contains its own Comparator settings. The ordinary Lean axiom and kernel checks above are independent of Comparator.

The SHA-256 list at the top level covers every other file in the archive. From the archive root, `sha256sum -c SHA256SUMS` checks the extracted contents.

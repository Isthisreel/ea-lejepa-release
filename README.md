# EA-LeJEPA

**Identifiability of LeJEPA World Models beyond the Factor-Two Condition**  
*Innovation conditions, class crowding, and a limit of Gaussian alignment*  
Ismaël Monfroy<br>
Hubble Research · independent research project<br>
Preprint v1.1 · 7 December 2026

[Read the paper (PDF)](artifacts/Monfroy_Identifiability_of_LeJEPA_World_Models_v1.1.pdf) · [Download the complete Lean companion (ZIP)](artifacts/EA-LeJEPA-Lean.zip) · [Browse the proofs](lean/README.md)

Four encoder outputs can each satisfy the innovation conditions and still capture only three of four latent directions. Take four Gaussian coordinates with rates `(1, 1, 3, 6)`. The encoder `(z₁, z₂, z₃, z₃)` repeats the third coordinate and omits the fastest one. Its output covariance has rank three (§4).

Why do different rates matter for LeJEPA? In a stationary Gaussian Ornstein–Uhlenbeck process, a nonlinear function of a slow coordinate can be more predictable than a fast coordinate. The earlier spectral analysis separates all linear modes from higher harmonics when the fastest rate is less than twice the slowest. EA-LeJEPA asks what additional conditions suffice to recover every latent direction beyond that bound. [Klindt, LeCun & Balestriero, Appendix F](https://arxiv.org/html/2605.26379v1#A6)

## Results

**Recovery at one horizon — verified in Lean (§§3–4).** Fix one positive prediction horizon. For each output, predict its future value by multiplying its current value by a scalar gain. Suppose the resulting residual has zero mean and a constant second moment conditional on the current latent state. A centered output of unit variance satisfying these population conditions agrees almost everywhere with a linear form in coordinates that share a single rate. [Lemma 1](lean/lean-4.28/EaLejepa/Lemma1Proof.lean)

If the outputs have finite fourth moments and their number equals the latent dimension, full-rank output covariance then guarantees recovery of every latent direction, for any spread of rates. The ambiguity is a permutation of the outputs and an invertible change of basis within each equal-rate group. [Theorem 2](lean/lean-4.28/EaLejepa/Theorem2Proof.lean)

**A limit of pure alignment — proved on paper (Appendix A.8).** In two dimensions, a smooth, invertible nonlinear encoder preserves the standard Gaussian law yet achieves lower alignment loss than every orthogonal linear encoder. The construction works for sufficiently short horizons at a rate ratio of four and on an interval immediately below four.

### What happened in training?

I extended the training objective while keeping the original encoder architecture and training budget. The theorem uses exact conditional moments at one horizon. The experiment uses a weaker penalty on sample correlations at three horizons (1, 2 and 8 times the base step). The simulated world has four latent coordinates with rates `(1, 1, 3, 6)`. Recovery is scored against the known latent variables (§5).

| Setting at rate ratio 6 | Passed the recovery criteria |
| --- | ---: |
| Regularized ZCA at the inherited weight | 0 of 15 runs |
| 10× SIGReg weight, with the innovation term | 3 of 3 matched seeds |
| 10× SIGReg weight, without the innovation term | 3 of 3 matched seeds |
| 10× SIGReg weight, with the term, including three additional seeds | 5 of 6 distinct seeds |

The same three seeds passed with and without the term. This comparison leaves its added benefit unresolved. Whether a training objective can reliably enforce the theorem’s population conditions from finite observations remains open.

## Reading the Lean proofs

**Documentation note · 12 December 2026.** Some [status comments](lean/lean-4.28/EaLejepa/Lemma1Proof.lean#L20) in both archived projects still describe Hermite completeness as an axiom. The release [proves completeness](lean/lean-4.28/EaLejepa/HermiteCompleteness.lean#L58). The [4.28 audit](lean/lean-4.28/evidence/release-axioms.log) and [4.35 audit](lean/lean-4.35/evidence/axioms.log) list only `propext`, `Classical.choice` and `Quot.sound`. The 52 entries in the combined 4.28 audit cover 44 paper declarations and eight integration declarations.

A [comment in Theorem2.lean](lean/lean-4.28/EaLejepa/Theorem2.lean#L70-L72) refers to an earlier draft of Appendix A.2. In [v1.1](artifacts/Monfroy_Identifiability_of_LeJEPA_World_Models_v1.1.pdf), the first conclusion explicitly requires positive variance for every output alongside (H1) and (H2). Full-rank covariance (H3) implies this requirement.

## Reproduce the formal results

The [v1.1 release](https://github.com/Isthisreel/ea-lejepa-release/releases/tag/v1.1) includes the paper, the Lean sources and SHA-256 checksums. The commands below check the formal results. Appendix A.8 gives the analytical argument for the alignment counterexample. Section 5 describes the training protocol and reports the results. The release does not include the training scripts, runnable experiment configurations or raw training logs.

The companion contains two standalone Lake projects with pinned public dependencies. Lean verifies the recovery lemma and identifiability theorem in both. The 4.28 project also proves the isotropic Gaussian correlation identity and degree-one linearity discussed in §8.

| Lean version | Sources | Axiom audit |
| --- | --- | --- |
| 4.28.0 | [Paper and §8 integration modules](lean/lean-4.28) | [52 declarations](lean/lean-4.28/audit/PrintReleaseAxioms.lean) |
| 4.35.0 | [Paper modules](lean/lean-4.35) | [44 declarations](lean/lean-4.35/audit/PrintAxioms.lean) |

With elan installed, run from the repository root:

```sh
cd lean/lean-4.28
lake exe cache get
lake build
lake env lean audit/PrintReleaseAxioms.lean > fresh-release-axioms.log
python3 ../verify_axioms.py audit/PrintReleaseAxioms.lean fresh-release-axioms.log
```

The [companion guide](lean/README.md) maps statements in the paper to Lean declarations and gives the 4.35 build instructions.

## License and permissions

On public release, the author's original paper content is licensed under CC BY 4.0. Anyone, including an industrial lab, may download and compile the Lean companion, run independent checks and report the results. Other rights in the author's companion files are reserved. The notice gives the full terms and the separate credit for Figure C.2. [License and permissions](LICENSE.md)

## Citation

Ismaël Monfroy (2026). *Identifiability of LeJEPA World Models beyond the Factor-Two Condition: Innovation conditions, class crowding, and a limit of Gaussian alignment*. Preprint v1.1. [Citation metadata](CITATION.cff)

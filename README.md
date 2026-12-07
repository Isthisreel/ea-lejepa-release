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

**A limit of pure alignment — proved on paper (Appendix A.8).** In two dimensions, at a speed ratio of four and for sufficiently short prediction horizons, the paper constructs a smooth nonlinear change of coordinates that preserves the standard Gaussian law and achieves strictly lower alignment loss than every orthogonal linear encoder.

**Training — experimental result (§5).** Training uses a surrogate for the conditional moments above. At a speed ratio of six and ten times the inherited SIGReg weight, all three matched seeds passed the recovery criteria with the innovation term. The same three passed when it was removed. How to enforce the theorem’s population conditions from finite observations remains open.

## Reproduce the formal results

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

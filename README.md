# EA-LeJEPA

**Identifiability of LeJEPA World Models beyond the Factor-Two Condition**  
*Innovation conditions, class crowding, and a limit of Gaussian alignment*  
Ismaël Monfroy · Preprint v1.1 · 7 December 2026

[Read the paper (PDF)](artifacts/Monfroy_Identifiability_of_LeJEPA_World_Models_v1.1.pdf) · [Download the complete Lean companion (ZIP)](artifacts/EA-LeJEPA-Lean.zip) · [Browse the proofs](lean/README.md)

Can a predictive representation lose track of a fast variable even when it has an output for every latent dimension? This paper studies stationary Gaussian Ornstein–Uhlenbeck dynamics whose latent coordinates evolve at different rates.

## Results

- **Recovery from one prediction horizon (§§3–4).** Two conditional moments of the prediction residual force each nonconstant output to be linear within a single rate class. When the output and latent dimensions agree, full-rank output covariance forces recovery of all classes, for any spread of rates.
- **A limit of pure alignment (Appendix A.8).** At a speed ratio of four and sufficiently short horizons, a smooth transformation preserving the exact Gaussian law achieves lower alignment loss than every orthogonal linear encoder.
- **Training experiments (§5).** At a speed ratio of six and increased Gaussian regularization, all three seeds of a matched ablation passed the recovery criteria both with and without the innovation term. This leaves open how to enforce the population conditions during training.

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

## Citation

Ismaël Monfroy (2026). *Identifiability of LeJEPA World Models beyond the Factor-Two Condition: Innovation conditions, class crowding, and a limit of Gaussian alignment*. Preprint v1.1. [Citation metadata](CITATION.cff)

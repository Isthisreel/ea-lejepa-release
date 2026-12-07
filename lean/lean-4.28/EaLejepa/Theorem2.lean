import EaLejepa.Gaussian
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# EaLejepa.Theorem2 — formal statement of Theorem 2

Text of the note (§4, "Discussion draft v0.7" sent by the project lead on
2026-10-27; §2, §3, A.1, A.2 identical to `refs/lemma1_theorem2_source.md`,
where §4 does not appear — see LEAN_JOURNAL.md):

> **Theorem 2 (anisotropic identifiability up to permutation).** *Assume each
> $\psi_j \in L^4(\gamma_n)$, and: (H1) $K_i > 0$ for all $i$; (H2) for each
> output $j$ there exists $a_j \in \mathbb R$ such that
> $r_j = \psi_j(z') - a_j \psi_j(z)$ satisfies conditions (i)–(ii) of Lemma 1
> at a common horizon $h > 0$; and*
>
> - *(H3) [non-degeneracy, joint] $\mathrm{Cov}(\psi(z))$ is invertible — or
>   the stronger*
> - *(H3′) [exact whitening] $\mathrm{Cov}(\psi(z)) = I_m$.*
>
> *Then each $\psi_j = \langle q_j, z\rangle$ is linear intra-class with
> $a_j = e^{-\kappa_j h}$, and: under (H3) the $q_j$ are linearly independent,
> whence $m_\kappa := \#\{j : \kappa_j = \kappa\} \le d_\kappa$ per class and
> $m \le n$; under (H3′) the family $\{q_j : \kappa_j = \kappa\}$ is
> orthonormal in $\mathbb R^{C_\kappa}$. If moreover $m = n$, then
> $\psi(z) = Qz$ with $Q$ invertible and block-diagonal by class up to a
> permutation of rows; under (H3′), each block lies in $O(d_\kappa)$, and if
> all $K_i$ are distinct, $\psi(z) = \Pi S z$ (permutation and signs). No
> condition on $K_{\max}/K_{\min}$ is required, and one horizon suffices.*

Reading of the last sentence: "and if all `K_i` are distinct, `ψ(z) = ΠSz`"
is formalised under (H3′) only ("whence, if …"), the reading established by
`theorem2_PiS_needs_whitening` (`EaLejepa/Theorem2Controls.lean`) and
recorded in LEAN_JOURNAL.md. The quotation above is kept verbatim from draft
v0.7 (`refs/theorem2_statement_source.md`); the corrected statement of the
note (commit f2864e6, `refs/theorem2_statement_corrected_source.md`) reads
"whence, if" and is otherwise identical. Appendix A.2, conclusion (1), as
corrected ("(H1)+(H2), with Var(ψ_j(z)) > 0 for every j, which (H3)
implies"), is covered by `output_linear_of_var_pos` and
`var_pos_of_det_ne_zero` (`EaLejepa/Theorem2Proof.lean`).

Correspondence:

| note                                         | Lean                                                    |
|----------------------------------------------|---------------------------------------------------------|
| `ψ_j ∈ L⁴(γ_n)`                              | `∀ j, MemLp (ψ j) 4 (stdGaussian n)`                    |
| (H1) `K_i > 0`                               | `PositiveRates K`                                       |
| (H2) `∃ a_j`, (i)–(ii), common horizon `h > 0` | `0 < h`, `∀ a`, then `∀ j`, (i) and (ii) for `ψ j`, `a j` |
| (H3) `Cov(ψ(z))` invertible                  | `(covMatrix ψ).det ≠ 0`                                 |
| (H3′) `Cov(ψ(z)) = I_m`                      | `covMatrix ψ = 1`                                       |
| `ψ_j = ⟨q_j, z⟩` intra-class, `a_j = e^{−κ_j h}` | support of `q j` in `C_{κ j}` (non-empty class), `ψ j =ᵐ ⟨q j, ·⟩`, `a j = exp(−κ j h)` |
| (H3): `q_j` linearly independent             | `LinearIndependent ℝ q`                                 |
| `m_κ ≤ d_κ` per class, `m ≤ n`               | `∀ c, Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c}`, `m ≤ n` |
| (H3′) `{q_j : κ_j = κ}` orthonormal in `ℝ^{C_κ}` | `κ j = κ k → ⟨q_j, q_k⟩ = δ_{jk}` (supports in `C_κ`) |
| `m = n`: `ψ(z) = Qz`, `Q` invertible         | `IsUnit (ΠQ)`, `ΠQ = (q (π i) i')` (rows reindexed by `π`) |
| block-diagonal by class up to a row permutation | `π : Fin n ≃ Fin m`, `κ (π i) = K i`, `q (π i) i' ≠ 0 → K i' = K i` |
| (H3′) each block in `O(d_κ)`                 | block `C_c × C_c` of `ΠQ` in `Matrix.orthogonalGroup`  |
| (H3′), `K_i` distinct: `ψ(z) = ΠSz`          | `∃ π s, s i = ±1 ∧ ψ (π i) =ᵐ s i · zᵢ`                 |

Interpretation choices (recorded in LEAN_JOURNAL.md, reviewed by an
independent panel: no blocking finding and nothing to correct):
* "ψ = ΠSz" is placed under (H3′) ∧ `m = n` ∧ `K` injective. This is the only
  true reading (under (H3) alone, `ψ = 2z₀` is a counterexample:
  `theorem2_PiS_needs_whitening`), and the one of Appendix A.2 ("(H3′) is
  required only … to pass from "Q invertible" to "ΠS"").
* "block-diagonal by class, up to a permutation of rows": the columns keep
  the order of the coordinates; after reindexing the rows by `π`, every
  non-zero coefficient lies in a block `C_κ × C_κ` (which coincides with the
  form `diag(Q_κ)` when the coordinates are sorted by class).
* The "intra-class linear" conclusion is stated under (H3)/(H3′), as in
  §4. Appendix A.2 announces it "(H1)+(H2) alone", which is false
  (`theorem2_conclusion1_needs_H3`): discrepancy in the note, reported.
* `κ (π i) = K i` makes `m_κ = d_κ` explicit (Appendix A.2 (4)); a
  consequence of the other clauses, not a strengthening.

## Status

| component                                         | status                                   |
|---------------------------------------------------|------------------------------------------|
| statements `Theorem2Statement`, `Theorem2StatementWhitened` | statements, no `sorry`         |
| proofs `theorem2`, `theorem2_whitened`            | VERIFIED, 1 axiom (`EaLejepa.Theorem2Proof`) |
| checks                                            | VERIFIED (`EaLejepa.Theorem2Controls`)   |
-/

open MeasureTheory

namespace EaLejepa

/-- Covariance matrix `Cov(ψ(z))_{jk} = E[ψ_j ψ_k] − E[ψ_j] E[ψ_k]` under `γ_n`. -/
noncomputable def covMatrix {n m : ℕ} (ψ : Fin m → (Fin n → ℝ) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => ∫ z, ψ j z * ψ k z ∂stdGaussian n -
    (∫ z, ψ j z ∂stdGaussian n) * ∫ z, ψ k z ∂stdGaussian n

/-- **Theorem 2 under (H3)** (joint non-degeneracy). -/
def Theorem2Statement : Prop :=
  ∀ (n m : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ) (a : Fin m → ℝ),
    (∀ j, MemLp (ψ j) 4 (stdGaussian n)) →
    PositiveRates K →
    0 < h →
    (∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧ ResidualCondSecondMomentConst K h (ψ j) (a j)) →
    (covMatrix ψ).det ≠ 0 →
    ∃ (κ : Fin m → ℝ) (q : Fin m → Fin n → ℝ),
      (∀ j, (timescaleClass K (κ j)).Nonempty ∧
        (∀ i, q j i ≠ 0 → i ∈ timescaleClass K (κ j)) ∧
        (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q j i * z i) ∧
        a j = Real.exp (-κ j * h)) ∧
      LinearIndependent ℝ q ∧
      (∀ c : ℝ, Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c}) ∧
      m ≤ n ∧
      (m = n → ∃ π : Fin n ≃ Fin m,
        (∀ i, κ (π i) = K i) ∧
        IsUnit (Matrix.of fun i i' => q (π i) i') ∧
        (∀ i i', q (π i) i' ≠ 0 → K i' = K i))

/-- **Theorem 2 under (H3′)** (exact whitening). -/
def Theorem2StatementWhitened : Prop :=
  ∀ (n m : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ) (a : Fin m → ℝ),
    (∀ j, MemLp (ψ j) 4 (stdGaussian n)) →
    PositiveRates K →
    0 < h →
    (∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧ ResidualCondSecondMomentConst K h (ψ j) (a j)) →
    covMatrix ψ = 1 →
    ∃ (κ : Fin m → ℝ) (q : Fin m → Fin n → ℝ),
      (∀ j, (timescaleClass K (κ j)).Nonempty ∧
        (∀ i, q j i ≠ 0 → i ∈ timescaleClass K (κ j)) ∧
        (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q j i * z i) ∧
        a j = Real.exp (-κ j * h)) ∧
      LinearIndependent ℝ q ∧
      (∀ c : ℝ, Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c}) ∧
      m ≤ n ∧
      (∀ j k, κ j = κ k → ∑ i, q j i * q k i = if j = k then 1 else 0) ∧
      (m = n → ∃ π : Fin n ≃ Fin m,
        (∀ i, κ (π i) = K i) ∧
        IsUnit (Matrix.of fun i i' => q (π i) i') ∧
        (∀ i i', q (π i) i' ≠ 0 → K i' = K i) ∧
        (∀ c : ℝ, (Matrix.of fun (i i' : {i // K i = c}) => q (π i) i') ∈
          Matrix.orthogonalGroup {i // K i = c} ℝ)) ∧
      (m = n → Function.Injective K → ∃ (π : Fin n ≃ Fin m) (s : Fin n → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, ψ (π i) =ᵐ[stdGaussian n] fun z => s i * z i)

end EaLejepa

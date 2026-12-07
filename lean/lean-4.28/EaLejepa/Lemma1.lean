import EaLejepa.Gaussian

/-!
# EaLejepa.Lemma1 — formal statement of Lemma 1

Text of the note (refs/lemma1_theorem2_source.md, §3):

> **Lemma 1.** Let `ψ ∈ L²(γ_n)` with `E[ψ] = 0`, `E[ψ²] = 1`; let `K_i > 0`
> for all `i` and fix any single horizon `h > 0`. Suppose there exists
> `a ∈ ℝ` such that the residual `r = ψ(z') − a ψ(z)` satisfies
> (i) `E[r ∣ z] = 0`, and (ii) `E[r² ∣ z] = const` almost surely.
> Then `ψ(z) = ⟨q, z⟩` with `supp(q) ⊆ C_κ` for a single class `C_κ`, and
> `a = e^{−κh}`.

Hypothesis-by-hypothesis correspondence:

| note                               | Lean                                        |
|------------------------------------|---------------------------------------------|
| `ψ ∈ L²(γ_n)`                      | `MemLp ψ 2 (stdGaussian n)`                 |
| `E[ψ] = 0`                         | `∫ z, ψ z ∂stdGaussian n = 0`               |
| `E[ψ²] = 1`                        | `∫ z, ψ z ^ 2 ∂stdGaussian n = 1`           |
| `K_i > 0` for all `i`              | `PositiveRates K`                           |
| horizon `h > 0`                    | `0 < h`                                     |
| `a ∈ ℝ` with (i) and (ii)          | `∀ a`, `ResidualCondMeanZero K h ψ a`, `ResidualCondSecondMomentConst K h ψ a` |
| `ψ(z) = ⟨q, z⟩` (in `L²`)          | `ψ =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i` |
| `supp(q) ⊆ C_κ`                    | `∀ i, q i ≠ 0 → i ∈ timescaleClass K κ`     |
| "a single class `C_κ`"             | a single `κ`, with `(timescaleClass K κ).Nonempty` |
| `a = e^{−κh}`                      | `a = Real.exp (-κ * h)`                     |

Differences of form, recorded in LEAN_JOURNAL.md: `E[· ∣ z]` is realized by
the integral in `η` (`condExpGivenZ`, see `EaLejepa.Gaussian`), and the same
proposition written with `MeasureTheory.condExp` (`Lemma1StatementCondExp`,
`EaLejepa.CondExp`) is also proved; "`C_κ` is a class" is read as
`C_κ ≠ ∅` (a consequence of `E[ψ²] = 1`, hence `q ≠ 0`).

## Status

| component                           | status                                  |
|-------------------------------------|-----------------------------------------|
| statement `Lemma1Statement`         | statement (milestone 1), no `sorry`     |
| proof: `EaLejepa.lemma1`            | VERIFIED, 1 axiom: completeness (`EaLejepa.Lemma1Proof`) |
| step 1 (`EaLejepa.step1`)           | VERIFIED, 1 axiom: completeness (`EaLejepa.Step1`) |
| step 2 (`EaLejepa.step2`)           | VERIFIED, axiom-free (`EaLejepa.Step2`) |
| step 3 (`EaLejepa.step3`)           | VERIFIED, axiom-free (`EaLejepa.Step3`) |
| `condExp` version (`lemma1_condExp`) | VERIFIED, 1 axiom: completeness (`EaLejepa.CondExp`) |
-/

open MeasureTheory

namespace EaLejepa

/-- **Lemma 1 of the note** (formal statement; proof: `EaLejepa.lemma1`). -/
def Lemma1Statement : Prop :=
  ∀ (n : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : (Fin n → ℝ) → ℝ),
    MemLp ψ 2 (stdGaussian n) →
    ∫ z, ψ z ∂stdGaussian n = 0 →
    ∫ z, ψ z ^ 2 ∂stdGaussian n = 1 →
    PositiveRates K →
    0 < h →
    ∀ a : ℝ,
      ResidualCondMeanZero K h ψ a →
      ResidualCondSecondMomentConst K h ψ a →
      ∃ (κ : ℝ) (q : Fin n → ℝ),
        (timescaleClass K κ).Nonempty ∧
        (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
        (ψ =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧
        a = Real.exp (-κ * h)

end EaLejepa

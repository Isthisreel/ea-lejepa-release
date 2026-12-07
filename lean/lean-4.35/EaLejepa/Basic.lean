import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# EaLejepa.Basic — rates, multi-indices, eigenvalues, classes, level sets

Combinatorial objects of §2 of the note (refs/lemma1_theorem2_source.md),
independent of any measure.

| object in the note                                | Lean name           |
|---------------------------------------------------|---------------------|
| (H1) `K_i > 0` for all `i`                        | `PositiveRates`     |
| multi-index `α ∈ ℕⁿ`                              | `MultiIndex`        |
| `⟨α, K⟩ = Σᵢ αᵢ Kᵢ`                               | `rate`              |
| `λ_α = e^{−h⟨α, K⟩}` (eigenvalue of `T_h`)        | `eigenvalue`        |
| class `C_κ = {i : K_i = κ}`                       | `timescaleClass`    |
| `κ := −(ln a)/h`                                  | `rateOfGain`        |
| `{α : ⟨α, K⟩ = κ}`                                | `levelSet`          |
| `E_a = {α : ⟨α, K⟩ = κ}`, `κ = −(ln a)/h`         | `eigenSupport`      |

## Status

| component          | status     |
|--------------------|------------|
| definitions        | (definitions, nothing to prove) |
-/

namespace EaLejepa

/-- Strictly positive rates, hypothesis (H1) of the note. -/
def PositiveRates {n : ℕ} (K : Fin n → ℝ) : Prop := ∀ i, 0 < K i

/-- Multi-indices `α ∈ ℕⁿ` indexing the Hermite basis `H_α`. -/
abbrev MultiIndex (n : ℕ) := Fin n → ℕ

/-- `⟨α, K⟩ = Σᵢ αᵢ Kᵢ`. -/
def rate {n : ℕ} (K : Fin n → ℝ) (α : MultiIndex n) : ℝ :=
  ∑ i, (α i : ℝ) * K i

/-- `λ_α = e^{−h⟨α, K⟩}`: eigenvalue of `T_h` on `H_α` (Mehler). -/
noncomputable def eigenvalue {n : ℕ} (K : Fin n → ℝ) (h : ℝ) (α : MultiIndex n) : ℝ :=
  Real.exp (-h * rate K α)

/-- Timescale class `C_κ = {i : K_i = κ}`. -/
def timescaleClass {n : ℕ} (K : Fin n → ℝ) (κ : ℝ) : Set (Fin n) :=
  {i | K i = κ}

/-- `κ := −(ln a)/h`, the rate associated with the gain `a` at horizon `h`. It is
only meaningful in the note for `a ∈ (0,1)`; elsewhere `Real.log` returns a
conventional value, of no consequence since step 1 proves `a = e^{−κh}`. -/
noncomputable def rateOfGain (h a : ℝ) : ℝ :=
  -Real.log a / h

/-- Level set `{α : ⟨α, K⟩ = κ}`. -/
def levelSet {n : ℕ} (K : Fin n → ℝ) (κ : ℝ) : Set (MultiIndex n) :=
  {α | rate K α = κ}

/-- `E_a = {α : ⟨α, K⟩ = κ}` with `κ = −(ln a)/h` (note, §3 and Appendix A.1). -/
noncomputable def eigenSupport {n : ℕ} (K : Fin n → ℝ) (h a : ℝ) : Set (MultiIndex n) :=
  levelSet K (rateOfGain h a)

end EaLejepa

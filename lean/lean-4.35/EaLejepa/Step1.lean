import EaLejepa.Step1Coeff
import EaLejepa.Stationarity
import EaLejepa.Axioms
import EaLejepa.MehlerL2

/-!
# EaLejepa.Step1 — step 1 of Lemma 1 (function level)

Appendix A.1, step 1: (i) ⟺ `T_h ψ = a ψ` ⟹ `c_α (λ_α − a) = 0` for all `α`
⟹ `ψ` is supported on `E_a = {α : ⟨α, K⟩ = κ}`, `a = e^{−κh}`, and `E_a` is
finite since all `K_i` are `> 0`.

## Status

| component                                              | status                 |
|--------------------------------------------------------|------------------------|
| `H_0 = 1`, `c_0(ψ) = E[ψ]`                              | VERIFIED               |
| a.s. integrability of `η ↦ ψ(z')` (Fubini + stationarity) | VERIFIED            |
| (i) ⟺ `T_h ψ = a ψ` a.e.                               | VERIFIED               |
| `λ_α c_α = a c_α` for all `α`                           | VERIFIED (Mehler `L²` proved, `EaLejepa.MehlerL2`) |
| some `c_α ≠ 0` with `α ≠ 0` (`E ψ = 0`, `E ψ² = 1`)     | VERIFIED (completeness axiom) |
| **step 1** (`step1`, `step1_eigenSupport`)              | VERIFIED (completeness axiom) |
-/

open MeasureTheory

namespace EaLejepa

variable {n : ℕ}

theorem normHermite_zero (x : ℝ) : normHermite 0 x = 1 := by
  simp [normHermite]

/-- `H_0 = 1`. -/
theorem hermiteMulti_zero : hermiteMulti (0 : MultiIndex n) = fun _ => 1 := by
  funext z
  simp [hermiteMulti, normHermite_zero]

/-- `c_0(ψ) = E[ψ]`. -/
theorem hermiteCoeff_zero (ψ : (Fin n → ℝ) → ℝ) :
    hermiteCoeff ψ 0 = ∫ z, ψ z ∂stdGaussian n := by
  simp [hermiteCoeff, hermiteMulti_zero]

/-- For `ψ ∈ L²(γ_n)`, `η ↦ ψ(z')` is integrable for almost every `z`
(stationarity of the OU transition, proved, then Fubini). -/
theorem integrable_comp_ouStep_ae {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n)) :
    ∀ᵐ z ∂stdGaussian n, Integrable (fun η => ψ (ouStep K h z η)) (stdGaussian n) := by
  have hmp := ouStep_measurePreserving (K := K) (h := h) (fun i => (hK i).le) hh.le
  have hL2 : MemLp (ψ ∘ fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouStep K h p.1 p.2) 2
      ((stdGaussian n).prod (stdGaussian n)) := hψ.comp_measurePreserving hmp
  exact (hL2.integrable (by norm_num)).prod_right_ae

/-- `E[r ∣ z] = (T_h ψ)(z) − a ψ(z)` for almost every `z`. -/
theorem condExpGivenZ_residual_ae {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n)) (a : ℝ) :
    ∀ᵐ z ∂stdGaussian n,
      condExpGivenZ (residual K h ψ a) z = transitionOp K h ψ z - a * ψ z := by
  filter_upwards [integrable_comp_ouStep_ae hK hh hψ] with z hint
  simp only [condExpGivenZ, residual, transitionOp]
  rw [integral_sub hint (integrable_const _), integral_const]
  simp

/-- **(i) ⟺ `T_h ψ = a ψ`** (almost everywhere). -/
theorem condMeanZero_iff_transitionOp {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K)
    (hh : 0 < h) {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n)) (a : ℝ) :
    ResidualCondMeanZero K h ψ a ↔
      transitionOp K h ψ =ᵐ[stdGaussian n] fun z => a * ψ z := by
  constructor
  · intro hi
    filter_upwards [hi, condExpGivenZ_residual_ae hK hh hψ a] with z hz hr
    linarith
  · intro hT
    filter_upwards [hT, condExpGivenZ_residual_ae hK hh hψ a] with z hz hr
    rw [hr, hz, sub_self]

/-- (i) ⟹ `λ_α c_α = a c_α` for all `α` (Mehler formula on `L²`,
`hermiteCoeff_transitionOp`, proved in `EaLejepa.MehlerL2`). -/
theorem eigen_coeff_of_condMeanZero {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K)
    (hh : 0 < h) {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n)) {a : ℝ}
    (hi : ResidualCondMeanZero K h ψ a) (α : MultiIndex n) :
    eigenvalue K h α * hermiteCoeff ψ α = a * hermiteCoeff ψ α := by
  have hT := (condMeanZero_iff_transitionOp hK hh hψ a).mp hi
  rw [← hermiteCoeff_transitionOp hK hh hψ α, hermiteCoeff, hermiteCoeff,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT] with z hz
  rw [hz, mul_assoc]

/-- `E[ψ] = 0` and `E[ψ²] = 1` ⟹ some coefficient `c_α ≠ 0` with `α ≠ 0`
(completeness axiom). -/
theorem exists_ne_zero_hermiteCoeff {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n))
    (hmean : ∫ z, ψ z ∂stdGaussian n = 0) (hvar : ∫ z, ψ z ^ 2 ∂stdGaussian n = 1) :
    ∃ α : MultiIndex n, α ≠ 0 ∧ hermiteCoeff ψ α ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ α : MultiIndex n, hermiteCoeff ψ α = 0 := by
    intro α
    by_cases hα : α = 0
    · rw [hα, hermiteCoeff_zero]
      exact hmean
    · exact hcon α hα
  have h0 := ae_eq_zero_of_hermiteCoeff_eq_zero hψ hall
  have hsq : ∫ z, ψ z ^ 2 ∂stdGaussian n = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (h0.mono fun z hz => by simp only [hz, Pi.zero_apply]; ring)]
    simp
  rw [hsq] at hvar
  exact zero_ne_one hvar

/-- **Step 1 of Lemma 1.** Under the hypotheses of Lemma 1 and (i), there exists
`κ > 0` such that `a = e^{−κh}`, every multi-index in the Hermite support of
`ψ` satisfies `⟨α, K⟩ = κ`, and `{α : ⟨α, K⟩ = κ}` is finite. -/
theorem step1 {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n))
    (hmean : ∫ z, ψ z ∂stdGaussian n = 0) (hvar : ∫ z, ψ z ^ 2 ∂stdGaussian n = 1)
    {a : ℝ} (hi : ResidualCondMeanZero K h ψ a) :
    ∃ κ : ℝ, 0 < κ ∧ a = Real.exp (-κ * h) ∧
      (∀ α, hermiteCoeff ψ α ≠ 0 → α ∈ levelSet K κ) ∧ (levelSet K κ).Finite := by
  obtain ⟨κ, hκ, ha, hsupp⟩ := step1_coeff hK hh (hermiteCoeff ψ) a
    (eigen_coeff_of_condMeanZero hK hh hψ hi) (exists_ne_zero_hermiteCoeff hψ hmean hvar)
  exact ⟨κ, hκ, ha, hsupp, levelSet_finite hK κ⟩

/-- **Step 1, form of the note**: with `κ = −(ln a)/h`, we have `κ > 0`,
`a = e^{−κh} ∈ (0,1)`, `supp(ψ) ⊆ E_a` and `E_a` finite. -/
theorem step1_eigenSupport {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n))
    (hmean : ∫ z, ψ z ∂stdGaussian n = 0) (hvar : ∫ z, ψ z ^ 2 ∂stdGaussian n = 1)
    {a : ℝ} (hi : ResidualCondMeanZero K h ψ a) :
    0 < rateOfGain h a ∧ a = Real.exp (-rateOfGain h a * h) ∧ 0 < a ∧ a < 1 ∧
      (∀ α, hermiteCoeff ψ α ≠ 0 → α ∈ eigenSupport K h a) ∧
      (eigenSupport K h a).Finite :=
  step1_coeff_eigenSupport hK hh (hermiteCoeff ψ) a
    (eigen_coeff_of_condMeanZero hK hh hψ hi) (exists_ne_zero_hermiteCoeff hψ hmean hvar)

end EaLejepa

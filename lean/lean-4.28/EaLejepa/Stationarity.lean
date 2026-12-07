import EaLejepa.Gaussian

/-!
# EaLejepa.Stationarity — stationarity of the Ornstein–Uhlenbeck transition

If `z ∼ γ_n` and `η ∼ γ_n` are independent, `z' = ouStep K h z η` is again
distributed as `γ_n` (when `Kᵢ h ≥ 0`, hence `ρᵢ ∈ (0,1]`). Proved from Mathlib:
`gaussianReal_map_const_mul`, `gaussianReal_conv_gaussianReal`,
`measurePreserving_arrowProdEquivProdArrow`, `measurePreserving_pi`.
Used for the a.s. integrability of `η ↦ ψ(z')` for `ψ ∈ L²(γ_n)` (step 1).

## Status

| component                                                   | status   |
|-------------------------------------------------------------|----------|
| `(x, y) ↦ ρx + σy` is measure-preserving `𝒩(0,1)⊗𝒩(0,1) → 𝒩(0,1)` if `ρ²+σ²=1` | VERIFIED |
| `(z, η) ↦ z'` is measure-preserving `γ_n ⊗ γ_n → γ_n`      | VERIFIED |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

variable {n : ℕ}

/-- `ρX + σY ∼ 𝒩(0,1)` for independent `X, Y ∼ 𝒩(0,1)` and `ρ² + σ² = 1`. -/
theorem measurePreserving_gaussian_mix (ρ σ : ℝ) (hρσ : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) where
  measurable := by fun_prop
  map_eq := by
    have hcomp : (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (ρ * ·) (σ * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    change Measure.conv _ _ = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · ext
      simp [hρσ]

/-- **Stationarity**: `(z, η) ↦ z'` maps `γ_n ⊗ γ_n` to `γ_n`. -/
theorem ouStep_measurePreserving {K : Fin n → ℝ} {h : ℝ} (hK : ∀ i, 0 ≤ K i) (hh : 0 ≤ h) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouStep K h p.1 p.2)
      ((stdGaussian n).prod (stdGaussian n)) (stdGaussian n) := by
  have h1 := MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1))
  have hρ : ∀ i, ouCoeff K h i ^ 2 ≤ 1 := by
    intro i
    have : ouCoeff K h i ≤ 1 := by
      rw [ouCoeff, Real.exp_le_one_iff]
      nlinarith [hK i]
    have : 0 < ouCoeff K h i := Real.exp_pos _
    nlinarith
  have h2 := measurePreserving_pi (fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => gaussianReal 0 1)
    (f := fun i p => ouCoeff K h i * p.1 + Real.sqrt (1 - ouCoeff K h i ^ 2) * p.2)
    (fun i => measurePreserving_gaussian_mix _ _ (by
      rw [Real.sq_sqrt (by linarith [hρ i])]; ring))
  exact h2.comp h1

end EaLejepa

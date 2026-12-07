import EaLejepa.Stationarity

/-!
# EaLejepa.Reversibility — reversibility of the Ornstein–Uhlenbeck transition

With `ρᵢ = ouCoeff K h i ∈ (0,1]` and `σᵢ = √(1 − ρᵢ²)`, the map
`Φ(z, η) = (z', σ⊙z − ρ⊙η)`, where `z' = ouStep K h z η = ρ⊙z + σ⊙η`, preserves
`γ_n ⊗ γ_n` and satisfies `ouStep K h z' (σ⊙z − ρ⊙η) = z` (since `ρ² + σ² = 1`).
In other words the stationary pair `(z, z')` has the same law as `(z', z)`:
this is the reversibility used to prove the Mehler formula on `L²`
(`EaLejepa.MehlerL2`).

Proved from Mathlib: 2D via characteristic functions
(`charFunDual_prod`, `charFunDual_map`, `charFun_gaussianReal`,
`Measure.ext_of_charFunDual`), then passage to `n` dimensions as in
`EaLejepa.Stationarity` (`measurePreserving_arrowProdEquivProdArrow`,
`measurePreserving_pi`).

## Status

| component                                                              | status   |
|------------------------------------------------------------------------|----------|
| characteristic function of `𝒩(0,1) ⊗ 𝒩(0,1)`                          | VERIFIED |
| `(x, y) ↦ (ρx + σy, σx − ρy)` preserves `𝒩(0,1) ⊗ 𝒩(0,1)` if `ρ²+σ²=1`  | VERIFIED |
| `(z, η) ↦ (z', σ⊙z − ρ⊙η)` preserves `γ_n ⊗ γ_n`                       | VERIFIED |
| `ouStep K h z' (σ⊙z − ρ⊙η) = z`                                        | VERIFIED |
-/

open MeasureTheory ProbabilityTheory Complex

namespace EaLejepa

variable {n : ℕ}

/-- Characteristic function (dual form) of `𝒩(0,1) ⊗ 𝒩(0,1)`:
`E[exp(i L(X, Y))] = exp(−(L(1,0)² + L(0,1)²)/2)`. -/
theorem charFunDual_gaussianReal_prod (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((gaussianReal 0 1).prod (gaussianReal 0 1)) L =
      cexp (-(((L (1, 0)) ^ 2 + (L (0, 1)) ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : ∀ ℓ : StrongDual ℝ ℝ,
      charFunDual (gaussianReal 0 1) ℓ = cexp (-((ℓ 1 ^ 2 : ℝ) : ℂ) / 2) := by
    intro ℓ
    have hℓ : ∀ x : ℝ, ℓ x = ℓ 1 * x := by
      intro x
      rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    have : charFunDual (gaussianReal 0 1) ℓ = charFun (gaussianReal 0 1) (ℓ 1) := by
      rw [charFunDual_apply, charFun_apply_real]
      congr 1
      funext x
      rw [hℓ x]
      push_cast
      ring_nf
    rw [this, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [charFunDual_prod, h1, h1, ← Complex.exp_add]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  push_cast
  ring

/-- **Invariance under the orthogonal reflection** `(x, y) ↦ (ρx + σy, σx − ρy)`,
`ρ² + σ² = 1`: it preserves `𝒩(0,1) ⊗ 𝒩(0,1)`. -/
theorem measurePreserving_gaussian_reflection (ρ σ : ℝ) (hρσ : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (ρ * p.1 + σ * p.2, σ * p.1 - ρ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) where
  measurable := by fun_prop
  map_eq := by
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ + σ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (σ • ContinuousLinearMap.fst ℝ ℝ ℝ - ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hA : (fun p : ℝ × ℝ => (ρ * p.1 + σ * p.2, σ * p.1 - ρ * p.2)) = ⇑A := by
      funext p
      simp [A]
    rw [hA]
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_map, charFunDual_gaussianReal_prod, charFunDual_gaussianReal_prod]
    have hL : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := by
      intro a b
      rw [show ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hA10 : A (1, 0) = (ρ, σ) := by simp [A]
    have hA01 : A (0, 1) = (σ, -ρ) := by simp [A]
    simp only [ContinuousLinearMap.comp_apply, hA10, hA01]
    have key : (ρ * L (1, 0) + σ * L (0, 1)) ^ 2 + (σ * L (1, 0) + -ρ * L (0, 1)) ^ 2 =
        L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
      linear_combination (L (1, 0) ^ 2 + L (0, 1) ^ 2) * hρσ
    rw [hL ρ σ, hL σ (-ρ), key]

/-- Reversibility partner: `(z, η) ↦ σ⊙z − ρ⊙η`, with `ρᵢ = ouCoeff K h i`
and `σᵢ = √(1 − ρᵢ²)`. -/
noncomputable def ouReverse (K : Fin n → ℝ) (h : ℝ) (z η : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sqrt (1 - ouCoeff K h i ^ 2) * z i - ouCoeff K h i * η i

theorem ouCoeff_sq_le_one {K : Fin n → ℝ} {h : ℝ} (hK : ∀ i, 0 ≤ K i) (hh : 0 ≤ h)
    (i : Fin n) : ouCoeff K h i ^ 2 ≤ 1 := by
  have : ouCoeff K h i ≤ 1 := by
    rw [ouCoeff, Real.exp_le_one_iff]
    nlinarith [hK i]
  have : 0 < ouCoeff K h i := Real.exp_pos _
  nlinarith

/-- **Reversibility**: `(z, η) ↦ (z', σ⊙z − ρ⊙η)` maps `γ_n ⊗ γ_n` to
`γ_n ⊗ γ_n`. -/
theorem ouPair_measurePreserving {K : Fin n → ℝ} {h : ℝ} (hK : ∀ i, 0 ≤ K i) (hh : 0 ≤ h) :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (ouStep K h p.1 p.2, ouReverse K h p.1 p.2))
      ((stdGaussian n).prod (stdGaussian n)) ((stdGaussian n).prod (stdGaussian n)) := by
  have e := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have h1 := MeasurePreserving.symm _ e
  have h2 := measurePreserving_pi (fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun i p => (ouCoeff K h i * p.1 + Real.sqrt (1 - ouCoeff K h i ^ 2) * p.2,
      Real.sqrt (1 - ouCoeff K h i ^ 2) * p.1 - ouCoeff K h i * p.2))
    (fun i => measurePreserving_gaussian_reflection _ _ (by
      rw [Real.sq_sqrt (by linarith [ouCoeff_sq_le_one hK hh i])]; ring))
  exact (e.comp h2).comp h1

/-- `ouStep K h z' (σ⊙z − ρ⊙η) = z`: `Φ` reverses the Ornstein–Uhlenbeck step. -/
theorem ouStep_ouStep_ouReverse {K : Fin n → ℝ} {h : ℝ} (hK : ∀ i, 0 ≤ K i) (hh : 0 ≤ h)
    (z η : Fin n → ℝ) : ouStep K h (ouStep K h z η) (ouReverse K h z η) = z := by
  funext i
  simp only [ouStep, ouReverse]
  have hσ : Real.sqrt (1 - ouCoeff K h i ^ 2) ^ 2 = 1 - ouCoeff K h i ^ 2 :=
    Real.sq_sqrt (by linarith [ouCoeff_sq_le_one hK hh i])
  linear_combination z i * hσ

end EaLejepa

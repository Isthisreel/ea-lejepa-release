import EaLejepa.MehlerPointwise
import EaLejepa.Reversibility

/-!
# EaLejepa.MehlerL2 — Mehler's formula on `L²(γ_n)`, coefficient form (PROVED)

For `ψ ∈ L²(γ_n)`, `K_i > 0`, `h > 0` and every multi-index `α`:
`⟨T_h ψ, H_α⟩ = λ_α ⟨ψ, H_α⟩`, `λ_α = e^{−h⟨α, K⟩}`.

This was an axiom at milestones 1 and 2 (`EaLejepa/Axioms.lean`); it is now a
theorem, with the same name and the same statement, without any
project-specific axiom. Proof (reversibility, `EaLejepa.Reversibility`): with
`Φ(z, η) = (z', σ⊙z − ρ⊙η)`, which preserves `γ_n ⊗ γ_n` and satisfies
`ouStep (Φ(z, η)) = z`,
```
∫ (T_h ψ) H_α dγ_n = ∫∫ ψ(z') H_α(z) d(γ_n ⊗ γ_n)        (Fubini)
                   = ∫∫ ψ(z) H_α(z') d(γ_n ⊗ γ_n)        (change of variables Φ)
                   = ∫ ψ (T_h H_α) dγ_n = λ_α ∫ ψ H_α dγ_n (Fubini, pointwise Mehler).
```
Integrability: `ψ(z')` and `H_α(z)` are in `L²(γ_n ⊗ γ_n)` (stationarity
`ouStep_measurePreserving`, polynomials in every `L^p`), so their product is
integrable (Hölder).

## Status

| component                                                | status   |
|----------------------------------------------------------|----------|
| Mehler `c_α(T_h ψ) = λ_α c_α(ψ)` on `L²(γ_n)`             | VERIFIED |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

/-- **Mehler (coefficient form).** For `ψ ∈ L²(γ_n)`, `K_i > 0`, `h > 0`:
`⟨T_h ψ, H_α⟩ = λ_α ⟨ψ, H_α⟩`, with `λ_α = e^{−h⟨α, K⟩}`.

This is "`T_h` is diagonal in the Hermite basis" (note, §2): reversibility
of the stationary pair `(z, z')` (`E[ψ(z') H_α(z)] = E[ψ(z) H_α(z')]`) and
`T_h H_α = λ_α H_α` (pointwise Mehler formula, `transitionOp_hermiteMulti`).
Former axiom of the same name; proved axiom-free at milestone 3. -/
theorem hermiteCoeff_transitionOp {n : ℕ} {K : Fin n → ℝ} {h : ℝ}
    (hK : PositiveRates K) (hh : 0 < h) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : MemLp ψ 2 (stdGaussian n)) (α : MultiIndex n) :
    hermiteCoeff (transitionOp K h ψ) α = eigenvalue K h α * hermiteCoeff ψ α := by
  have hK0 : ∀ i, 0 ≤ K i := fun i => (hK i).le
  have hS := ouStep_measurePreserving (K := K) (h := h) hK0 hh.le
  have hR := ouPair_measurePreserving (K := K) (h := h) hK0 hh.le
  have hH : MemLp (hermiteMulti α) 2 (stdGaussian n) :=
    memLp_of_mem_polyFun (hermiteMulti_mem α) 2 (by norm_num)
  -- `F(z, η) = ψ(z') H_α(z)` is integrable for `γ_n ⊗ γ_n` (product of two `L²` functions).
  have hψS : MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ψ (ouStep K h p.1 p.2)) 2
      ((stdGaussian n).prod (stdGaussian n)) := hψ.comp_measurePreserving hS
  have hHf : MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) => hermiteMulti α p.1) 2
      ((stdGaussian n).prod (stdGaussian n)) :=
    hH.comp_measurePreserving measurePreserving_fst
  have hF : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ψ (ouStep K h p.1 p.2) * hermiteMulti α p.1) ((stdGaussian n).prod (stdGaussian n)) :=
    hψS.integrable_mul hHf
  -- `F ∘ Φ = G`, `G(z, η) = ψ(z) H_α(z')`.
  have hFR : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      ψ (ouStep K h (ouStep K h p.1 p.2) (ouReverse K h p.1 p.2)) *
          hermiteMulti α (ouStep K h p.1 p.2) =
        ψ p.1 * hermiteMulti α (ouStep K h p.1 p.2) := by
    intro p
    rw [ouStep_ouStep_ouReverse hK0 hh.le]
  have hG : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ψ p.1 * hermiteMulti α (ouStep K h p.1 p.2)) ((stdGaussian n).prod (stdGaussian n)) :=
    (hR.integrable_comp_of_integrable hF).congr (ae_of_all _ fun p => hFR p)
  -- Change of variables `Φ`.
  have hchange : ∫ p, ψ (ouStep K h p.1 p.2) * hermiteMulti α p.1
        ∂((stdGaussian n).prod (stdGaussian n)) =
      ∫ p, ψ p.1 * hermiteMulti α (ouStep K h p.1 p.2)
        ∂((stdGaussian n).prod (stdGaussian n)) := by
    have hmap := integral_map (μ := (stdGaussian n).prod (stdGaussian n))
      hR.measurable.aemeasurable
      (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ψ (ouStep K h p.1 p.2) * hermiteMulti α p.1)
      (by rw [hR.map_eq]; exact hF.aestronglyMeasurable)
    rw [hR.map_eq] at hmap
    rw [hmap]
    exact integral_congr_ae (ae_of_all _ fun p => hFR p)
  calc hermiteCoeff (transitionOp K h ψ) α
      = ∫ z, ∫ η, ψ (ouStep K h z η) * hermiteMulti α z ∂stdGaussian n ∂stdGaussian n := by
        simp only [hermiteCoeff, transitionOp, condExpGivenZ, integral_mul_const]
    _ = ∫ p, ψ (ouStep K h p.1 p.2) * hermiteMulti α p.1
          ∂((stdGaussian n).prod (stdGaussian n)) := (integral_prod _ hF).symm
    _ = ∫ p, ψ p.1 * hermiteMulti α (ouStep K h p.1 p.2)
          ∂((stdGaussian n).prod (stdGaussian n)) := hchange
    _ = ∫ z, ∫ η, ψ z * hermiteMulti α (ouStep K h z η) ∂stdGaussian n ∂stdGaussian n :=
        integral_prod _ hG
    _ = ∫ z, ψ z * transitionOp K h (hermiteMulti α) z ∂stdGaussian n := by
        simp only [transitionOp, condExpGivenZ, integral_const_mul]
    _ = ∫ z, ψ z * (eigenvalue K h α * hermiteMulti α z) ∂stdGaussian n := by
        simp_rw [transitionOp_hermiteMulti hK hh]
    _ = eigenvalue K h α * hermiteCoeff ψ α := by
        rw [hermiteCoeff, ← integral_const_mul]
        congr 1
        funext z
        ring

end EaLejepa

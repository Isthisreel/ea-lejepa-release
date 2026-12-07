import EaLejepa.HermiteMulti
import EaLejepa.MehlerPointwise

/-!
# EaLejepa.Mehler — Mehler's formula on finite Hermite sums (axiom-free)

The pointwise Mehler formula `T_h H_α = λ_α H_α` (1D and nD) is in
`EaLejepa.MehlerPointwise` (moved at milestone 3, same names and statements);
its `L²` form, `hermiteCoeff_transitionOp`, is PROVED in `EaLejepa.MehlerL2`
(it was an axiom at milestones 1 and 2).

Consequence: for a finite sum `P = Σ_{α∈F} c_α H_α` with `F` in a single
level `{⟨α, K⟩ = κ}`, `T_h P = e^{−κh} P` everywhere, so (i) holds with
`a = e^{−κh}`. Used for the sanity-check counterexamples and the converse.

## Status

| component                                   | status   |
|---------------------------------------------|----------|
| `η ↦ H_α(z')` integrable for every `z`       | VERIFIED |
| `T_h P = Σ c_α λ_α H_α` everywhere           | VERIFIED |
| `T_h P = e^{−κh} P` if `F ⊆ {⟨·, K⟩ = κ}`    | VERIFIED |
| `c_β(T_h P) = λ_β c_β(P)` (finite case of `hermiteCoeff_transitionOp`) | VERIFIED |
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace EaLejepa

variable {n : ℕ}

theorem integrable_hermiteMulti_ouStep {K : Fin n → ℝ} {h : ℝ} (α : MultiIndex n)
    (z : Fin n → ℝ) :
    Integrable (fun η => hermiteMulti α (ouStep K h z η)) (stdGaussian n) := by
  simp only [hermiteMulti, ouStep]
  refine Integrable.fintype_prod (f := fun j t => normHermite (α j)
    (ouCoeff K h j * z j + Real.sqrt (1 - ouCoeff K h j ^ 2) * t)) fun j => ?_
  have := integrable_poly ((C (Real.sqrt ((α j).factorial))⁻¹ * He (α j)).comp
    (C (ouCoeff K h j * z j) + C (Real.sqrt (1 - ouCoeff K h j ^ 2)) * X))
  refine this.congr (ae_of_all _ fun t => ?_)
  simp [eval_comp, normHermite_eq, div_eq_inv_mul]

/-- `T_h (Σ_{α∈F} c_α H_α) = Σ_{α∈F} c_α λ_α H_α` at every point. -/
theorem transitionOp_hermiteSum {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ) (z : Fin n → ℝ) :
    transitionOp K h (hermiteSum F c) z =
      ∑ α ∈ F, c α * (eigenvalue K h α * hermiteMulti α z) := by
  simp only [transitionOp, condExpGivenZ, hermiteSum]
  rw [integral_finset_sum _ fun α _ => (integrable_hermiteMulti_ouStep α z).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (transitionOp_hermiteMulti hK hh α z)

/-- If `F ⊆ {⟨·, K⟩ = κ}`, then `T_h P = e^{−κh} P` everywhere, so (i) holds
with `a = e^{−κh}`. -/
theorem condMeanZero_hermiteSum {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {κ : ℝ} (F : Finset (MultiIndex n)) (hF : ∀ α ∈ F, α ∈ levelSet K κ)
    (c : MultiIndex n → ℝ) :
    ResidualCondMeanZero K h (hermiteSum F c) (Real.exp (-κ * h)) := by
  rw [condMeanZero_iff_transitionOp hK hh
    (memLp_of_mem_polyFun (hermiteSum_mem_polyFun F c) 2 (by norm_num))]
  refine ae_of_all _ fun z => ?_
  show _ = Real.exp (-κ * h) * hermiteSum F c z
  rw [transitionOp_hermiteSum hK hh]
  simp only [hermiteSum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hr : rate K α = κ := hF α hα
  rw [eigenvalue, hr]
  ring_nf

end EaLejepa

namespace EaLejepa

variable {n : ℕ}

/-- **Finite case of `hermiteCoeff_transitionOp`**: statement proved directly
(axiom-free) for every finite sum `Σ_{α∈F} c_α H_α`. This was the consistency
check of the former Mehler axiom; since milestone 3, the general
`L²(γ_n)` case is itself proved (`EaLejepa.MehlerL2`). -/
theorem hermiteCoeff_transitionOp_hermiteSum {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K)
    (hh : 0 < h) (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ) (β : MultiIndex n) :
    hermiteCoeff (transitionOp K h (hermiteSum F c)) β =
      eigenvalue K h β * hermiteCoeff (hermiteSum F c) β := by
  have hT : transitionOp K h (hermiteSum F c) =
      hermiteSum F (fun α => c α * eigenvalue K h α) := by
    funext z
    rw [transitionOp_hermiteSum hK hh, hermiteSum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hT, hermiteCoeff_hermiteSum, hermiteCoeff_hermiteSum]
  split_ifs <;> ring

end EaLejepa

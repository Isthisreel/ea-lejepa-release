import EaLejepa.HermiteCharFun
import EaLejepa.HermiteSpan
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Completeness of the Hermite basis for the standard Gaussian

A function orthogonal to every Hermite polynomial has zero moments against
all powers of linear forms. Its Gaussian exponential integrability permits
the characteristic-function argument of `EaLejepa.HermiteCharFun`.
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

private theorem integrable_exp_linear_stdGaussian {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun z => Real.exp (∑ i, a i * z i)) (stdGaussian n) := by
  unfold stdGaussian
  simpa only [Real.exp_sum] using
    (Integrable.fintype_prod (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun i x => Real.exp (a i * x))
      (fun i => integrable_exp_mul_gaussianReal (a i)))

private theorem integrable_exp_dual_stdGaussian {n : ℕ}
    (ℓ : StrongDual ℝ (Fin n → ℝ)) (c : ℝ) :
    Integrable (fun z => Real.exp (c * ℓ z)) (stdGaussian n) := by
  refine (integrable_exp_linear_stdGaussian (fun i => c * ℓ (Pi.single i 1))).congr
    (ae_of_all _ fun z => ?_)
  change Real.exp (∑ i, (c * ℓ (Pi.single i 1)) * z i) = Real.exp (c * ℓ z)
  have hℓ : ℓ z = ∑ i, ℓ (Pi.single i 1) * z i :=
    linearForm_apply_eq_sum ℓ.toLinearMap z
  rw [hℓ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

private theorem memLp_exp_abs_dual_stdGaussian {n : ℕ}
    (ℓ : StrongDual ℝ (Fin n → ℝ)) :
    MemLp (fun z => Real.exp |ℓ z|) 2 (stdGaussian n) := by
  have hcont : Continuous (fun z => Real.exp |ℓ z|) :=
    Real.continuous_exp.comp ℓ.continuous.abs
  apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
  refine ((integrable_exp_dual_stdGaussian ℓ 2).add
    (integrable_exp_dual_stdGaussian ℓ (-2))).mono' (hcont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
  change ‖Real.exp |ℓ z| ^ 2‖ ≤ Real.exp (2 * ℓ z) + Real.exp (-2 * ℓ z)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two, ← Real.exp_add,
    ← two_mul]
  by_cases hz : 0 ≤ ℓ z
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hz), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- **Completeness of the Hermite basis.** An element of `L²(γ_n)` all of whose
Hermite coefficients vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_hermiteCoeff_eq_zero {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hψ : MemLp ψ 2 (stdGaussian n)) (hc : ∀ α : MultiIndex n, hermiteCoeff ψ α = 0) :
    ψ =ᵐ[stdGaussian n] 0 := by
  apply ae_eq_zero_of_integral_directional_powers_eq_zero
    (hψ.integrable (by norm_num))
  · intro ℓ
    have hAbs : MemLp (fun z => |ψ z|) 2 (stdGaussian n) := by
      simpa only [Real.norm_eq_abs] using hψ.norm
    exact hAbs.integrable_mul (memLp_exp_abs_dual_stdGaussian ℓ)
  · intro ℓ k
    exact integral_mul_linearForm_pow_eq_zero hψ hc ℓ.toLinearMap k

end EaLejepa

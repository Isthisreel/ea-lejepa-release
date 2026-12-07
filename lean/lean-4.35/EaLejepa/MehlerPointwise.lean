import EaLejepa.Hermite1D

/-!
# EaLejepa.MehlerPointwise — pointwise Mehler formula (proved, axiom-free)

`T_h H_α = λ_α H_α` AT EVERY POINT, for every multi-index `α`:
* 1D: `∫ He_k(ρx + σt) d𝒩(0,1)(t) = ρᵏ He_k(x)` if `ρ² + σ² = 1` (three-term
  recurrence + Stein's identity);
* nD: product over the coordinates (Fubini), `∏ⱼ ρⱼ^{αⱼ} = e^{−h⟨α,K⟩}`.

Content moved as is (same names, same statements, same proofs) from
`EaLejepa/Mehler.lean` and, for `integral_prod_coord`, from
`EaLejepa/HermiteMulti.lean` (milestone 3): this file must precede
`EaLejepa.Step1` in the import graph, because the Mehler formula on `L²`
(`EaLejepa.MehlerL2`), used by step 1, depends on it.

## Status

| component                                   | status   |
|---------------------------------------------|----------|
| `∫ ∏ⱼ gⱼ(zⱼ) dγ_n = ∏ⱼ ∫ gⱼ d𝒩(0,1)`         | VERIFIED |
| Mehler 1D `E[He_k(ρx + σZ)] = ρᵏ He_k(x)`    | VERIFIED |
| Mehler nD `T_h H_α = λ_α H_α` everywhere     | VERIFIED |
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace EaLejepa

local notation "γ₁" => gaussianReal 0 1

variable {n : ℕ}

theorem integral_prod_coord (g : Fin n → ℝ → ℝ) :
    ∫ z, ∏ j, g j (z j) ∂stdGaussian n = ∏ j, ∫ x, g j x ∂γ₁ :=
  integral_fintype_prod_eq_prod (fun j => g j)

theorem integral_eval_add (p q : ℝ[X]) :
    ∫ t, (p + q).eval t ∂γ₁ = ∫ t, p.eval t ∂γ₁ + ∫ t, q.eval t ∂γ₁ := by
  simp_rw [eval_add]
  exact integral_add (integrable_poly p) (integrable_poly q)

theorem integral_eval_sub (p q : ℝ[X]) :
    ∫ t, (p - q).eval t ∂γ₁ = ∫ t, p.eval t ∂γ₁ - ∫ t, q.eval t ∂γ₁ := by
  simp_rw [eval_sub]
  exact integral_sub (integrable_poly p) (integrable_poly q)

theorem integral_eval_C_mul (a : ℝ) (p : ℝ[X]) :
    ∫ t, (C a * p).eval t ∂γ₁ = a * ∫ t, p.eval t ∂γ₁ := by
  simp_rw [eval_mul, eval_C]
  exact integral_const_mul _ _

/-- Three-term recurrence: `He_{k+2} = X He_{k+1} − (k+1) He_k`. -/
theorem He_succ_succ (k : ℕ) : He (k + 2) = X * He (k + 1) - C ((k : ℝ) + 1) * He k := by
  rw [He_succ (k + 1), derivative_He_succ]
  simp

/-- **Mehler 1D**: `∫ He_k(ρx + σt) d𝒩(0,1)(t) = ρᵏ He_k(x)` if `ρ² + σ² = 1`. -/
theorem integral_He_affine {ρ σ : ℝ} (hρσ : ρ ^ 2 + σ ^ 2 = 1) (x : ℝ) (k : ℕ) :
    ∫ t, (He k).eval (ρ * x + σ * t) ∂γ₁ = ρ ^ k * (He k).eval x := by
  set A : ℝ[X] := C (ρ * x) + C σ * X with hA
  have hcomp : ∀ (p : ℝ[X]) (t : ℝ), p.eval (ρ * x + σ * t) = (p.comp A).eval t := by
    intro p t
    simp [hA, eval_comp]
  simp_rw [hcomp]
  -- We prove ranks `k` and `k + 1` simultaneously.
  suffices H : ∀ k, (∫ t, ((He k).comp A).eval t ∂γ₁ = ρ ^ k * (He k).eval x) ∧
      (∫ t, ((He (k + 1)).comp A).eval t ∂γ₁ = ρ ^ (k + 1) * (He (k + 1)).eval x) from (H k).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp [He_zero]
    · rw [show (0 : ℕ) + 1 = 1 from rfl, He_succ 0, He_zero]
      simp only [derivative_one, sub_zero, mul_one, X_comp, hA, integral_eval_add,
        integral_eval_C_mul, eval_X, integral_id_gaussianReal]
      simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    -- `He_{k+2} ∘ A = C(ρx) q₁ + C σ (X q₁) − C(k+1) q₀`
    have hpoly : (He (k + 2)).comp A = C (ρ * x) * (He (k + 1)).comp A +
        C σ * (X * (He (k + 1)).comp A) - C ((k : ℝ) + 1) * (He k).comp A := by
      rw [He_succ_succ, sub_comp, mul_comp, mul_comp, X_comp, C_comp, hA]
      ring
    -- Stein: `∫ t q₁(t) = ∫ q₁'(t) = σ (k+1) m_k`.
    have hstein : ∫ t, (X * (He (k + 1)).comp A).eval t ∂γ₁ =
        σ * ((k : ℝ) + 1) * ∫ t, ((He k).comp A).eval t ∂γ₁ := by
      simp_rw [eval_mul, eval_X]
      rw [stein, derivative_comp, derivative_He_succ]
      have : derivative A = C σ := by simp [hA]
      rw [this, mul_comp, add_comp, natCast_comp, one_comp]
      simp_rw [eval_mul, eval_C, eval_add, eval_natCast, eval_one]
      rw [← integral_const_mul]
      congr 1
      funext t
      ring
    show ∫ t, ((He (k + 2)).comp A).eval t ∂γ₁ = ρ ^ (k + 2) * (He (k + 2)).eval x
    rw [hpoly, integral_eval_sub, integral_eval_add, integral_eval_C_mul, integral_eval_C_mul,
      integral_eval_C_mul, hstein, ih.1, ih.2, He_succ_succ]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    have hσ : σ ^ 2 = 1 - ρ ^ 2 := by linarith
    linear_combination (↑k + 1) * ρ ^ k * eval x (He k) * hσ

/-- Mehler 1D for the `ĥ_k`. -/
theorem integral_normHermite_affine {ρ σ : ℝ} (hρσ : ρ ^ 2 + σ ^ 2 = 1) (x : ℝ) (k : ℕ) :
    ∫ t, normHermite k (ρ * x + σ * t) ∂γ₁ = ρ ^ k * normHermite k x := by
  simp_rw [normHermite_eq, div_eq_mul_inv]
  rw [integral_mul_const, integral_He_affine hρσ]
  ring

theorem ouCoeff_sq_add {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h) (i : Fin n) :
    ouCoeff K h i ^ 2 + Real.sqrt (1 - ouCoeff K h i ^ 2) ^ 2 = 1 := by
  have h1 : ouCoeff K h i ≤ 1 := by
    rw [ouCoeff, Real.exp_le_one_iff]
    nlinarith [hK i]
  have h0 : 0 < ouCoeff K h i := Real.exp_pos _
  rw [Real.sq_sqrt (by nlinarith)]
  ring

theorem prod_ouCoeff_pow (K : Fin n → ℝ) (h : ℝ) (α : MultiIndex n) :
    ∏ j, ouCoeff K h j ^ α j = eigenvalue K h α := by
  simp only [ouCoeff, ← Real.exp_nat_mul, eigenvalue, rate]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Mehler nD** (proved): `(T_h H_α)(z) = λ_α H_α(z)` for every `z`. -/
theorem transitionOp_hermiteMulti {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    (α : MultiIndex n) (z : Fin n → ℝ) :
    transitionOp K h (hermiteMulti α) z = eigenvalue K h α * hermiteMulti α z := by
  simp only [transitionOp, condExpGivenZ, hermiteMulti, ouStep]
  rw [integral_prod_coord (fun j t => normHermite (α j)
    (ouCoeff K h j * z j + Real.sqrt (1 - ouCoeff K h j ^ 2) * t))]
  simp_rw [integral_normHermite_affine (ouCoeff_sq_add hK hh _)]
  rw [Finset.prod_mul_distrib, prod_ouCoeff_pow]

end EaLejepa

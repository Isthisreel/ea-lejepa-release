import EaLejepa.PolyLp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# EaLejepa.Hermite1D — Hermite polynomials under `𝒩(0,1)` (proved, axiom-free)

Facts absent from Mathlib v4.28.0, proved here:

* Stein's identity `E[Z q(Z)] = E[q'(Z)]` (integration by parts against the
  Gaussian density);
* `E[He_n(Z) q(Z)] = E[q⁽ⁿ⁾(Z)]` (iterated Stein, via `He_{n+1} = X He_n − He_n'`);
* Appell `He_{k+1}' = (k+1) He_k` and iterated derivatives;
* orthogonality `E[He_m He_k] = k! δ_{mk}`, hence orthonormality of the `ĥ_k`;
* `E[He_2 He_d²] = 2d·d!` and `E[He_4 He_d²] = 6d(d−1)·d!` (the linearization
  coefficients of step 3: these are quantities ≥ 0, > 0 as soon as `d ≥ 1`,
  resp. `d ≥ 2`).

## Status

| component                                       | status   |
|-------------------------------------------------|----------|
| Stein `E[Z q(Z)] = E[q'(Z)]`                    | VERIFIED |
| `E[He_n q] = E[q⁽ⁿ⁾]`                           | VERIFIED |
| Appell, iterated derivatives of `He_d`          | VERIFIED |
| 1D orthogonality / orthonormality               | VERIFIED |
| `E[He_2 He_d²]`, `E[He_4 He_d²]`                | VERIFIED |
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace EaLejepa

/-- `𝒩(0,1)`. -/
local notation "γ₁" => gaussianReal 0 1

theorem gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

theorem hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    funext y
    exact gaussianPDFReal_std y
  rw [h]
  have := (((hasDerivAt_pow 2 x).neg).div_const 2).exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert this using 1
  simp only [Nat.cast_ofNat, Pi.neg_apply]
  ring

theorem integrable_std_iff {f : ℝ → ℝ} :
    Integrable f γ₁ ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

theorem integrable_pdf_mul_poly (q : ℝ[X]) :
    Integrable (fun x => gaussianPDFReal 0 1 x * q.eval x) :=
  integrable_std_iff.mp (integrable_poly q)

/-- **Stein's identity** for a polynomial: `E[Z q(Z)] = E[q'(Z)]`, `Z ∼ 𝒩(0,1)`. -/
theorem stein (q : ℝ[X]) :
    ∫ x, x * q.eval x ∂γ₁ = ∫ x, (derivative q).eval x ∂γ₁ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have h1 : Integrable ((fun x => q.eval x) * fun x => -x * gaussianPDFReal 0 1 x) :=
    (integrable_pdf_mul_poly (-(X * q))).congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply, eval_neg, eval_mul, eval_X]; ring)
  have h2 : Integrable ((fun x => (derivative q).eval x) * gaussianPDFReal 0 1) :=
    (integrable_pdf_mul_poly (derivative q)).congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply]; ring)
  have h3 : Integrable ((fun x => q.eval x) * gaussianPDFReal 0 1) :=
    (integrable_pdf_mul_poly q).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => q.hasDerivAt x)
    (fun x _ => hasDerivAt_gaussianPDFReal_std x) h1 h2 h3
  have hl : ∫ x, gaussianPDFReal 0 1 x * (x * q.eval x) =
      -∫ x, q.eval x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]
    congr 1
    funext x
    ring
  rw [hl, ibp, neg_neg]
  congr 1
  funext x
  ring

theorem He_zero : He 0 = 1 := by
  simp [He]

theorem He_succ (k : ℕ) : He (k + 1) = X * He k - derivative (He k) := by
  simp [He, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

/-- Appell: `He_{k+1}' = (k+1) He_k`. -/
theorem derivative_He_succ (k : ℕ) : derivative (He (k + 1)) = ((k : ℝ[X]) + 1) * He k := by
  induction k with
  | zero => simp [He_succ, He_zero]
  | succ k ih =>
    rw [He_succ (k + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_add, derivative_natCast, derivative_one, zero_add, zero_mul,
      zero_add, He_succ k]
    push_cast
    ring

/-- Iterated derivatives: `He_d⁽ʲ⁾ = d(d−1)⋯(d−j+1) · He_{d−j}`. -/
theorem iterate_derivative_He (d j : ℕ) :
    derivative^[j] (He d) = (d.descFactorial j : ℝ) • He (d - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul]
    rcases Nat.lt_or_ge j d with hjd | hjd
    · obtain ⟨k, hk⟩ : ∃ k, d - j = k + 1 := ⟨d - j - 1, by omega⟩
      rw [hk, derivative_He_succ, show d - (j + 1) = k by omega, Nat.descFactorial_succ, hk]
      rw [smul_eq_C_mul, smul_eq_C_mul]
      push_cast
      simp only [map_add, map_mul, map_natCast, map_one]
      ring
    · rw [show d - j = 0 by omega, He_zero, derivative_one, smul_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (show d < j + 1 by omega)]
      simp

theorem integrable_poly' (q : ℝ[X]) : Integrable (fun x => q.eval x) γ₁ := integrable_poly q

/-- **Iterated Stein**: `E[He_n(Z) q(Z)] = E[q⁽ⁿ⁾(Z)]`. -/
theorem integral_He_mul (n : ℕ) (q : ℝ[X]) :
    ∫ x, (He n).eval x * q.eval x ∂γ₁ = ∫ x, (derivative^[n] q).eval x ∂γ₁ := by
  induction n generalizing q with
  | zero => simp [He_zero]
  | succ n ih =>
    have hsplit : (fun x => (He (n + 1)).eval x * q.eval x) =
        fun x => x * (He n * q).eval x - (derivative (He n) * q).eval x := by
      funext x
      simp only [He_succ, eval_sub, eval_mul, eval_X]
      ring
    rw [hsplit, integral_sub ((integrable_poly (X * (He n * q))).congr
      (ae_of_all _ fun x => by simp only [eval_mul, eval_X])) (integrable_poly _), stein,
      derivative_mul, ← integral_sub (integrable_poly _) (integrable_poly _)]
    have : (fun x => (derivative (He n) * q + He n * derivative q).eval x -
        (derivative (He n) * q).eval x) = fun x => (He n).eval x * (derivative q).eval x := by
      funext x
      simp only [eval_add, eval_mul]
      ring
    rw [this, ih, ← Function.iterate_succ_apply]

theorem integral_He_eval (k : ℕ) : ∫ x, (He k).eval x ∂γ₁ = if k = 0 then 1 else 0 := by
  have := integral_He_mul k 1
  simp only [eval_one, mul_one] at this
  rw [this]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iterate_derivative_eq_zero (by simp; omega)]
    simp [hk.ne']

/-- **Orthogonality**: `E[He_m He_k] = k! δ_{mk}`. -/
theorem integral_He_mul_He (m k : ℕ) :
    ∫ x, (He m).eval x * (He k).eval x ∂γ₁ = if m = k then (k.factorial : ℝ) else 0 := by
  rcases le_total m k with hmk | hkm
  · rw [integral_He_mul, iterate_derivative_He]
    simp only [eval_smul, smul_eq_mul]
    rw [integral_const_mul, integral_He_eval]
    by_cases h : m = k
    · subst h
      simp [Nat.descFactorial_self]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  · have hcomm : (fun x => (He m).eval x * (He k).eval x) =
        fun x => (He k).eval x * (He m).eval x := by
      funext x
      ring
    rw [hcomm, integral_He_mul, iterate_derivative_He]
    simp only [eval_smul, smul_eq_mul]
    rw [integral_const_mul, integral_He_eval]
    by_cases h : m = k
    · subst h
      simp [Nat.descFactorial_self]
    · rw [if_neg (by omega), if_neg h, mul_zero]

theorem sqrt_factorial_pos (k : ℕ) : 0 < Real.sqrt (k.factorial) :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)

/-- **Orthonormality** of the `ĥ_k = He_k/√(k!)` under `𝒩(0,1)`. -/
theorem integral_normHermite_mul (m k : ℕ) :
    ∫ x, normHermite m x * normHermite k x ∂γ₁ = if m = k then 1 else 0 := by
  simp_rw [normHermite_eq]
  have : (fun x => (He m).eval x / Real.sqrt (m.factorial) *
      ((He k).eval x / Real.sqrt (k.factorial))) = fun x =>
      (Real.sqrt (m.factorial) * Real.sqrt (k.factorial))⁻¹ *
        ((He m).eval x * (He k).eval x) := by
    funext x
    field_simp
  rw [this, integral_const_mul, integral_He_mul_He]
  by_cases h : m = k
  · subst h
    rw [if_pos rfl, if_pos rfl, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
      inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos m).ne')]
  · rw [if_neg h, if_neg h, mul_zero]

/-- One term of the Leibniz formula for `(He_d²)⁽ᵖ⁾`, integrated. -/
theorem integral_iterate_He_mul (d a b : ℕ) :
    ∫ x, (derivative^[a] (He d)).eval x * (derivative^[b] (He d)).eval x ∂γ₁ =
      if a = b ∧ a ≤ d then ((d.descFactorial a : ℝ)) ^ 2 * (d - a).factorial else 0 := by
  rw [iterate_derivative_He, iterate_derivative_He]
  simp only [eval_smul, smul_eq_mul]
  have : (fun x => (d.descFactorial a : ℝ) * (He (d - a)).eval x *
      ((d.descFactorial b : ℝ) * (He (d - b)).eval x)) = fun x =>
      ((d.descFactorial a : ℝ) * d.descFactorial b) *
        ((He (d - a)).eval x * (He (d - b)).eval x) := by
    funext x
    ring
  rw [this, integral_const_mul, integral_He_mul_He]
  by_cases hab : a = b ∧ a ≤ d
  · obtain ⟨rfl, had⟩ := hab
    simp [had, sq]
  · rw [if_neg hab]
    by_cases had : a ≤ d
    · by_cases hbd : b ≤ d
      · have : a ≠ b := fun h => hab ⟨h, had⟩
        rw [if_neg (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show d < b by omega)]
        simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show d < a by omega)]
      simp

theorem integral_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    ∫ x, (∑ i ∈ s, f i).eval x ∂γ₁ = ∑ i ∈ s, ∫ x, (f i).eval x ∂γ₁ := by
  simp_rw [eval_finset_sum]
  exact integral_finset_sum s fun i _ => integrable_poly (f i)

theorem integral_eval_nsmul (k : ℕ) (p : ℝ[X]) :
    ∫ x, (k • p).eval x ∂γ₁ = k * ∫ x, p.eval x ∂γ₁ := by
  simp_rw [eval_smul, nsmul_eq_mul]
  exact integral_const_mul _ _

theorem integral_eval_iterate_mul (d a b : ℕ) :
    ∫ x, (derivative^[a] (He d) * derivative^[b] (He d)).eval x ∂γ₁ =
      if a = b ∧ a ≤ d then ((d.descFactorial a : ℝ)) ^ 2 * (d - a).factorial else 0 := by
  simp_rw [eval_mul]
  exact integral_iterate_He_mul d a b

/-- `E[He_p He_d²] = E[(He_d²)⁽ᵖ⁾]`, expanded by Leibniz. -/
theorem integral_He_mul_sq_eq_sum (p d : ℕ) :
    ∫ x, (He p).eval x * ((He d).eval x * (He d).eval x) ∂γ₁ =
      ∑ k ∈ Finset.range p.succ, (p.choose k : ℝ) *
        (if p - k = k ∧ p - k ≤ d then ((d.descFactorial (p - k) : ℝ)) ^ 2 *
          (d - (p - k)).factorial else 0) := by
  have h := integral_He_mul p (He d * He d)
  simp only [eval_mul] at h
  rw [h, iterate_derivative_mul, integral_eval_sum]
  simp only [integral_eval_nsmul, integral_eval_iterate_mul]

/-- `E[He_2 He_d²] = 2d · d!`. -/
theorem integral_He_two_mul_sq (d : ℕ) :
    ∫ x, (He 2).eval x * ((He d).eval x * (He d).eval x) ∂γ₁ =
      2 * d * (d.factorial : ℝ) := by
  rw [integral_He_mul_sq_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp [Nat.factorial_succ]
    ring

/-- `E[He_4 He_d²] = 6d(d−1) · d!`. -/
theorem integral_He_four_mul_sq (d : ℕ) :
    ∫ x, (He 4).eval x * ((He d).eval x * (He d).eval x) ∂γ₁ =
      6 * d * (d - 1 : ℝ) * (d.factorial : ℝ) := by
  rw [integral_He_mul_sq_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases lt_or_ge d 2 with hd | hd
  · interval_cases d <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    simp [Nat.factorial_succ, Nat.descFactorial, Nat.choose]
    ring

end EaLejepa

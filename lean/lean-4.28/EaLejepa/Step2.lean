import EaLejepa.HermiteMulti

/-!
# EaLejepa.Step2 — step 2 of Lemma 1

Appendix A.1, step 2: with `ψ² = Σ_β d_β H_β`,
`E[r² ∣ z] = C + Σ_{β≠0} d_β (λ_β − a²) H_β(z)` (the constant term `β = 0`
is collected in `C`), and the constancy of `E[r² ∣ z]` forces, for every
`β ≠ 0`, `d_β = 0` or `⟨β, K⟩ = 2κ`.

Formal write-up (this is also the "passage (ii) ⟹ Var" that the note leaves
"to be written up properly"): for polynomial `P` satisfying (i) and (ii),
* `E[r² ∣ z] = T_h(P²)(z) − 2a P(z) T_h P(z) + a² P(z)²` a.e. (expansion of
  the square, integrability by stationarity);
* (i) gives `T_h P = a P`, hence `E[r² ∣ z] = T_h(P²) − a² P²` a.e.;
* (ii) gives `T_h(P²) = C + a² P²` a.e.; we take the coefficient of index
  `β ≠ 0` on both sides: `λ_β d_β = a² d_β` (Mehler on the left, orthogonality
  of `H_β` to constants on the right), where `d_β = ⟨P², H_β⟩`.
The passage from `ψ ∈ L²` to `P` (finite sum) is done by
`ae_eq_hermiteSum` and by transporting a.e. equalities along the OU
transition.

## Status

| component                                                   | status                 |
|-------------------------------------------------------------|------------------------|
| a.e. transport along `z ↦ z'`; (i), (ii) invariant          | VERIFIED               |
| `E[r² ∣ z] = T_h(P²) − 2aP T_hP + a²P²` a.e.                | VERIFIED               |
| **step 2**: `(λ_β − a²) d_β = 0` for `β ≠ 0`                 | VERIFIED (no project-specific axiom; Mehler `L²` proved) |
| `λ_β = a² ⟺ ⟨β, K⟩ = 2κ` (`a = e^{−κh}`)                    | VERIFIED               |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

variable {n : ℕ}

/-- A `γ_n`-a.e. equality transports along `z ↦ z'` (stationarity). -/
theorem ae_ae_comp_ouStep {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[stdGaussian n] g) :
    ∀ᵐ z ∂stdGaussian n, ∀ᵐ η ∂stdGaussian n, f (ouStep K h z η) = g (ouStep K h z η) := by
  have hmp := ouStep_measurePreserving (K := K) (h := h) (fun i => (hK i).le) hh.le
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae_eq hfg)

theorem residual_ae_congr {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ P : (Fin n → ℝ) → ℝ} (hψP : ψ =ᵐ[stdGaussian n] P) (a : ℝ) :
    ∀ᵐ z ∂stdGaussian n, ∀ᵐ η ∂stdGaussian n,
      residual K h ψ a z η = residual K h P a z η := by
  filter_upwards [ae_ae_comp_ouStep hK hh hψP, hψP] with z hz hz0
  filter_upwards [hz] with η hη
  simp only [residual, hη, hz0]

/-- (i) depends only on the class of `ψ` in `L²(γ_n)`. -/
theorem condMeanZero_congr {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {ψ P : (Fin n → ℝ) → ℝ} (hψP : ψ =ᵐ[stdGaussian n] P) (a : ℝ) :
    ResidualCondMeanZero K h ψ a ↔ ResidualCondMeanZero K h P a := by
  have key : ∀ᵐ z ∂stdGaussian n,
      condExpGivenZ (residual K h ψ a) z = condExpGivenZ (residual K h P a) z := by
    filter_upwards [residual_ae_congr hK hh hψP a] with z hz
    exact integral_congr_ae hz
  constructor
  · intro hi
    filter_upwards [hi, key] with z h1 h2
    rw [← h2, h1]
  · intro hi
    filter_upwards [hi, key] with z h1 h2
    rw [h2, h1]

/-- (ii) depends only on the class of `ψ` in `L²(γ_n)`. -/
theorem condSecondMomentConst_congr {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K)
    (hh : 0 < h) {ψ P : (Fin n → ℝ) → ℝ} (hψP : ψ =ᵐ[stdGaussian n] P) (a : ℝ) :
    ResidualCondSecondMomentConst K h ψ a ↔ ResidualCondSecondMomentConst K h P a := by
  have key : ∀ᵐ z ∂stdGaussian n,
      condExpGivenZ (fun z η => residual K h ψ a z η ^ 2) z =
        condExpGivenZ (fun z η => residual K h P a z η ^ 2) z := by
    filter_upwards [residual_ae_congr hK hh hψP a] with z hz
    refine integral_congr_ae ?_
    filter_upwards [hz] with η hη
    rw [hη]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC, key] with z h1 h2
    rw [← h2, h1]
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC, key] with z h1 h2
    rw [h2, h1]

theorem sq_mem_polyFun {P : (Fin n → ℝ) → ℝ} (hP : P ∈ polyFun n) :
    (fun z => P z ^ 2) ∈ polyFun n :=
  pow_mem hP 2

/-- `E[r² ∣ z] = T_h(P²)(z) − 2a P(z) (T_h P)(z) + a² P(z)²` for almost every `z`. -/
theorem condExpGivenZ_residual_sq_ae {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K)
    (hh : 0 < h) {P : (Fin n → ℝ) → ℝ} (hP : P ∈ polyFun n) (a : ℝ) :
    ∀ᵐ z ∂stdGaussian n,
      condExpGivenZ (fun z η => residual K h P a z η ^ 2) z =
        transitionOp K h (fun z => P z ^ 2) z - 2 * a * P z * transitionOp K h P z +
          a ^ 2 * P z ^ 2 := by
  have h1 := integrable_comp_ouStep_ae hK hh (memLp_of_mem_polyFun hP 2 (by norm_num))
  have h2 := integrable_comp_ouStep_ae hK hh
    (memLp_of_mem_polyFun (sq_mem_polyFun hP) 2 (by norm_num))
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [condExpGivenZ, residual, transitionOp]
  have : (fun η => (P (ouStep K h z η) - a * P z) ^ 2) = fun η =>
      P (ouStep K h z η) ^ 2 - (2 * a * P z) * P (ouStep K h z η) + a ^ 2 * P z ^ 2 := by
    funext η
    ring
  have i1 : Integrable (fun η => P (ouStep K h z η) ^ 2 - 2 * a * P z * P (ouStep K h z η))
      (stdGaussian n) := hz2.sub (hz1.const_mul _)
  have i2 : Integrable (fun η => 2 * a * P z * P (ouStep K h z η)) (stdGaussian n) :=
    hz1.const_mul _
  rw [this, integral_add i1 (integrable_const _), integral_sub hz2 i2, integral_const_mul,
    integral_const]
  simp

/-- **Step 2.** For polynomial `P` satisfying (i) and (ii), and `β ≠ 0`:
`(λ_β − a²) d_β = 0` with `d_β = ⟨P², H_β⟩`. -/
theorem step2 {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {P : (Fin n → ℝ) → ℝ} (hP : P ∈ polyFun n) {a : ℝ}
    (hi : ResidualCondMeanZero K h P a) (hii : ResidualCondSecondMomentConst K h P a)
    (β : MultiIndex n) (hβ : β ≠ 0) :
    (eigenvalue K h β - a ^ 2) * hermiteCoeff (fun z => P z ^ 2) β = 0 := by
  obtain ⟨C, hC⟩ := hii
  have hP2 := sq_mem_polyFun hP
  have hT := (condMeanZero_iff_transitionOp hK hh (memLp_of_mem_polyFun hP 2 (by norm_num))
    a).mp hi
  have hT2 : transitionOp K h (fun z => P z ^ 2) =ᵐ[stdGaussian n]
      fun z => C + a ^ 2 * P z ^ 2 := by
    filter_upwards [hC, condExpGivenZ_residual_sq_ae hK hh hP a, hT] with z h1 h2 h3
    rw [h2, h3] at h1
    linarith
  have hA1 := hermiteCoeff_transitionOp hK hh
    (memLp_of_mem_polyFun hP2 2 (by norm_num)) β
  have hcoef : hermiteCoeff (transitionOp K h (fun z => P z ^ 2)) β =
      a ^ 2 * hermiteCoeff (fun z => P z ^ 2) β := by
    rw [hermiteCoeff, integral_congr_ae (g := fun z => C * hermiteMulti β z +
        a ^ 2 * (P z ^ 2 * hermiteMulti β z)) (hT2.mono fun z hz => by rw [hz]; ring),
      integral_add ((integrable_of_mem_polyFun (hermiteMulti_mem β)).const_mul C)
        ((integrable_of_mem_polyFun_mul hP2 (hermiteMulti_mem β)).const_mul _),
      integral_const_mul, integral_const_mul, integral_hermiteMulti, if_neg hβ, mul_zero,
      zero_add, hermiteCoeff]
  rw [hA1] at hcoef
  rw [sub_mul, hcoef, sub_self]

/-- With `a = e^{−κh}`: `λ_β = a² ⟺ ⟨β, K⟩ = 2κ`. -/
theorem eigenvalue_eq_sq_iff {K : Fin n → ℝ} {h κ : ℝ} (hh : 0 < h) (β : MultiIndex n) :
    eigenvalue K h β = Real.exp (-κ * h) ^ 2 ↔ rate K β = 2 * κ := by
  rw [eigenvalue, ← Real.exp_nat_mul, Real.exp_eq_exp]
  constructor
  · intro heq
    have : h * rate K β = h * (2 * κ) := by push_cast at heq; linarith
    exact mul_left_cancel₀ hh.ne' this
  · intro heq
    rw [heq]
    push_cast
    ring

/-- **Step 2, form of the note**: `d_β ≠ 0`, `β ≠ 0` ⟹ `⟨β, K⟩ = 2κ`. -/
theorem step2_rate {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {P : (Fin n → ℝ) → ℝ} (hP : P ∈ polyFun n) {κ : ℝ}
    (hi : ResidualCondMeanZero K h P (Real.exp (-κ * h)))
    (hii : ResidualCondSecondMomentConst K h P (Real.exp (-κ * h)))
    (β : MultiIndex n) (hβ : β ≠ 0) (hd : hermiteCoeff (fun z => P z ^ 2) β ≠ 0) :
    rate K β = 2 * κ := by
  have := step2 hK hh hP hi hii β hβ
  rcases mul_eq_zero.mp this with h1 | h1
  · exact (eigenvalue_eq_sq_iff hh β).mp (sub_eq_zero.mp h1)
  · exact absurd h1 hd

end EaLejepa

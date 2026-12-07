import EaLejepa.Hermite1D
import EaLejepa.Step1

/-!
# EaLejepa.HermiteMulti — multivariate Hermite basis under `γ_n`

* orthonormality `⟨H_α, H_β⟩ = δ_{αβ}` (PROVED: product of the 1D
  orthonormalities, Fubini on `Measure.pi`);
* product formula `∫ H_α H_α' H_β dγ_n = ∏ⱼ L(αⱼ, α'ⱼ, βⱼ)` with
  `L(m, k, p) = ∫ ĥ_m ĥ_k ĥ_p d𝒩(0,1)`;
* `L(m, k, 0) = δ_{mk}`, `L(d, d, 2) = √2·d`, `L(d, d, 4) = d(d−1)√6/2`;
* coefficients of a finite sum `Σ_{α∈F} c_α H_α`, and: if `ψ ∈ L²(γ_n)` has
  its coefficients supported on a finite `F`, then `ψ = Σ_{α∈F} c_α H_α` a.e.
  (completeness axiom + orthonormality).

`integral_prod_coord` (Fubini on `Measure.pi`) now lives in
`EaLejepa.MehlerPointwise` (milestone 3: it must precede `EaLejepa.Step1`).

## Status

| component                                         | status                    |
|---------------------------------------------------|---------------------------|
| orthonormality of the `H_α`                       | VERIFIED                  |
| product formula, values of `L`                    | VERIFIED                  |
| coefficients of `Σ_{α∈F} c_α H_α`                 | VERIFIED                  |
| `ψ = Σ_{α∈F} c_α H_α` a.e. if support ⊆ `F`       | VERIFIED (completeness axiom) |
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace EaLejepa

local notation "γ₁" => gaussianReal 0 1

variable {n : ℕ}

/-- `L(m, k, p) = ∫ ĥ_m ĥ_k ĥ_p d𝒩(0,1)` (normalized linearization coefficient). -/
noncomputable def linCoeff (m k p : ℕ) : ℝ :=
  ∫ x, normHermite m x * normHermite k x * normHermite p x ∂γ₁

theorem normHermite_one (x : ℝ) : normHermite 1 x = x := by
  simp [normHermite_eq, He_succ, He_zero]

theorem linCoeff_zero (m k : ℕ) : linCoeff m k 0 = if m = k then 1 else 0 := by
  simp only [linCoeff, normHermite_zero, mul_one]
  exact integral_normHermite_mul m k

theorem linCoeff_self_eq (d p : ℕ) :
    linCoeff d d p = (Real.sqrt (d.factorial) * Real.sqrt (d.factorial) *
      Real.sqrt (p.factorial))⁻¹ *
      ∫ x, (He p).eval x * ((He d).eval x * (He d).eval x) ∂γ₁ := by
  rw [linCoeff, ← integral_const_mul]
  congr 1
  funext x
  simp only [normHermite_eq]
  field_simp

theorem sqrt_mul_self_factorial (d : ℕ) :
    Real.sqrt (d.factorial) * Real.sqrt (d.factorial) = d.factorial :=
  Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- `L(d, d, 2) = √2 · d`. -/
theorem linCoeff_self_two (d : ℕ) : linCoeff d d 2 = Real.sqrt 2 * d := by
  rw [linCoeff_self_eq, integral_He_two_mul_sq, sqrt_mul_self_factorial]
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2]
  have hd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- `L(d, d, 4) = d(d−1)√6/2`. -/
theorem linCoeff_self_four (d : ℕ) :
    linCoeff d d 4 = d * (d - 1 : ℝ) * Real.sqrt 6 / 2 := by
  rw [linCoeff_self_eq, integral_He_four_mul_sq, sqrt_mul_self_factorial]
  have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4]
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h24]
  have hd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hs : Real.sqrt 6 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

theorem linCoeff_self_two_nonneg (d : ℕ) : 0 ≤ linCoeff d d 2 := by
  rw [linCoeff_self_two]
  positivity

theorem linCoeff_self_two_pos {d : ℕ} (hd : 1 ≤ d) : 0 < linCoeff d d 2 := by
  rw [linCoeff_self_two]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

theorem linCoeff_self_four_nonneg (d : ℕ) : 0 ≤ linCoeff d d 4 := by
  rw [linCoeff_self_four]
  rcases Nat.lt_or_ge d 1 with hd | hd
  · interval_cases d
    simp
  · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    positivity

theorem linCoeff_self_four_pos {d : ℕ} (hd : 2 ≤ d) : 0 < linCoeff d d 4 := by
  rw [linCoeff_self_four]
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < (d : ℝ) - 1 := by linarith
  have : (0 : ℝ) < d := by linarith
  positivity

/-! ### Integrals of products of `H_α` -/

/-- **Orthonormality** of the `H_α` in `L²(γ_n)`. -/
theorem integral_hermiteMulti_mul (α β : MultiIndex n) :
    ∫ z, hermiteMulti α z * hermiteMulti β z ∂stdGaussian n = if α = β then 1 else 0 := by
  have : (fun z => hermiteMulti α z * hermiteMulti β z) =
      fun z => ∏ j, normHermite (α j) (z j) * normHermite (β j) (z j) := by
    funext z
    simp [hermiteMulti, Finset.prod_mul_distrib]
  rw [this, integral_prod_coord (fun j x => normHermite (α j) x * normHermite (β j) x)]
  simp_rw [integral_normHermite_mul]
  rw [Fintype.prod_boole]
  simp [funext_iff]

theorem hermiteMulti_zero' : hermiteMulti (0 : MultiIndex n) = fun _ => 1 := by
  funext z
  simp [hermiteMulti, normHermite_zero]

/-- `E[H_β] = δ_{β,0}`. -/
theorem integral_hermiteMulti (β : MultiIndex n) :
    ∫ z, hermiteMulti β z ∂stdGaussian n = if β = 0 then 1 else 0 := by
  have := integral_hermiteMulti_mul 0 β
  simp only [hermiteMulti_zero', one_mul] at this
  rw [this]
  by_cases h : β = 0
  · simp [h]
  · simp [h, Ne.symm h]

/-- Product formula: `∫ H_α H_α' H_β dγ_n = ∏ⱼ L(αⱼ, α'ⱼ, βⱼ)`. -/
theorem integral_hermiteMulti_mul_mul (α α' β : MultiIndex n) :
    ∫ z, hermiteMulti α z * hermiteMulti α' z * hermiteMulti β z ∂stdGaussian n =
      ∏ j, linCoeff (α j) (α' j) (β j) := by
  have : (fun z => hermiteMulti α z * hermiteMulti α' z * hermiteMulti β z) =
      fun z => ∏ j, normHermite (α j) (z j) * normHermite (α' j) (z j) *
        normHermite (β j) (z j) := by
    funext z
    simp [hermiteMulti, Finset.prod_mul_distrib]
  rw [this, integral_prod_coord
    (fun j x => normHermite (α j) x * normHermite (α' j) x * normHermite (β j) x)]
  rfl

/-! ### Finite Hermite sums -/

/-- `Σ_{α∈F} c_α H_α`. -/
noncomputable def hermiteSum (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  ∑ α ∈ F, c α * hermiteMulti α z

theorem hermiteSum_mem_polyFun (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ) :
    hermiteSum F c ∈ polyFun n :=
  hermiteSum_mem F c

theorem integrable_of_mem_polyFun_mul {f g : (Fin n → ℝ) → ℝ} (hf : f ∈ polyFun n)
    (hg : g ∈ polyFun n) : Integrable (fun z => f z * g z) (stdGaussian n) :=
  integrable_of_mem_polyFun (mul_mem hf hg)

/-- Coefficients of `Σ_{α∈F} c_α H_α`: `c_β` if `β ∈ F`, `0` otherwise. -/
theorem hermiteCoeff_hermiteSum (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ)
    (β : MultiIndex n) : hermiteCoeff (hermiteSum F c) β = if β ∈ F then c β else 0 := by
  rw [hermiteCoeff]
  simp_rw [hermiteSum, Finset.sum_mul]
  rw [integral_finset_sum _ fun α _ => (integrable_of_mem_polyFun_mul
    (Subalgebra.smul_mem _ (hermiteMulti_mem α) (c α)) (hermiteMulti_mem β)).congr
    (ae_of_all _ fun z => by simp [mul_assoc])]
  simp_rw [mul_assoc, integral_const_mul, integral_hermiteMulti_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

theorem integrable_mul_hermiteMulti {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n))
    (β : MultiIndex n) : Integrable (fun z => ψ z * hermiteMulti β z) (stdGaussian n) :=
  hψ.integrable_mul (memLp_of_mem_polyFun (hermiteMulti_mem β) 2 (by norm_num))

/-- If the coefficients of `ψ ∈ L²(γ_n)` are supported on `F`, then
`ψ = Σ_{α∈F} c_α H_α` almost everywhere (completeness axiom). -/
theorem ae_eq_hermiteSum {ψ : (Fin n → ℝ) → ℝ} (hψ : MemLp ψ 2 (stdGaussian n))
    (F : Finset (MultiIndex n)) (hsupp : ∀ α, hermiteCoeff ψ α ≠ 0 → α ∈ F) :
    ψ =ᵐ[stdGaussian n] hermiteSum F (hermiteCoeff ψ) := by
  have hP : MemLp (hermiteSum F (hermiteCoeff ψ)) 2 (stdGaussian n) :=
    memLp_of_mem_polyFun (hermiteSum_mem_polyFun _ _) 2 (by norm_num)
  have hdiff := ae_eq_zero_of_hermiteCoeff_eq_zero (hψ.sub hP) (fun β => by
    have hsplit : hermiteCoeff (ψ - hermiteSum F (hermiteCoeff ψ)) β =
        hermiteCoeff ψ β - hermiteCoeff (hermiteSum F (hermiteCoeff ψ)) β := by
      simp only [hermiteCoeff, Pi.sub_apply, sub_mul]
      exact integral_sub (integrable_mul_hermiteMulti hψ β)
        (integrable_mul_hermiteMulti hP β)
    rw [hsplit, hermiteCoeff_hermiteSum]
    by_cases hβ : β ∈ F
    · rw [if_pos hβ, sub_self]
    · rw [if_neg hβ, sub_zero]
      by_contra h
      exact hβ (hsupp β h))
  filter_upwards [hdiff] with z hz
  simpa [sub_eq_zero] using hz

end EaLejepa

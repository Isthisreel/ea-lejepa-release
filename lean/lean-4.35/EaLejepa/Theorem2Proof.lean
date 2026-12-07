import EaLejepa.Theorem2
import EaLejepa.Thm2LinAlg
import EaLejepa.Counterexamples

/-!
# EaLejepa.Theorem2Proof — proof of Theorem 2

Plan (note, §4 and Appendix A.2):
1. output by output: (i) and (H3) give `E[ψ_j] = 0` ("Mean-zero need not
   be postulated: it follows from (i) and (H3)"); (H3) also gives
   `E[ψ_j²] > 0`; the normalization `ψ_j/‖ψ_j‖` satisfies the hypotheses of
   Lemma 1 ("the normalization is a scale"), hence `ψ_j = ⟨q_j, z⟩`;
2. `Cov(ψ(z))` is the Gram matrix of the `q_j` (`Cov(z) = Iₙ`);
3. linear algebra (`EaLejepa.Thm2LinAlg`).

## Status

| component                                                   | status                      |
|-------------------------------------------------------------|-----------------------------|
| invariance of (i), (ii) under rescaling                     | VERIFIED                    |
| (H3) ⟹ no output is a.e. constant                           | VERIFIED                    |
| `Var(ψ_j) > 0` ⟹ not a.e. constant; (H3) ⟹ `Var(ψ_j) > 0`   | VERIFIED                    |
| (i) + not a.e. constant ⟹ `E[ψ_j] = 0` (hence under (H3))   | VERIFIED (completeness axiom) |
| reduction of one output to Lemma 1 (`output_linear`; per-output variants `output_linear_of_not_const`, `output_linear_of_var_pos` = Appendix A.2 (1) as corrected) | VERIFIED (completeness axiom) |
| `Cov(ψ(z)) = Gram(q)` for linear outputs                    | VERIFIED                    |
| **Theorem 2 under (H3)** (`theorem2`)                       | VERIFIED (completeness axiom) |
| **Theorem 2 under (H3′)** (`theorem2_whitened`)             | VERIFIED (completeness axiom) |
-/

/-! ### Output-by-output reduction -/

open MeasureTheory

namespace EaLejepa

variable {n m : ℕ}

/-- (i) is invariant under rescaling of `ψ`. -/
theorem condMeanZero_const_mul {K : Fin n → ℝ} {h : ℝ} {ψ : (Fin n → ℝ) → ℝ} {a : ℝ}
    (c : ℝ) (hi : ResidualCondMeanZero K h ψ a) :
    ResidualCondMeanZero K h (fun z => c * ψ z) a := by
  filter_upwards [hi] with z hz
  have : condExpGivenZ (residual K h (fun z => c * ψ z) a) z =
      c * condExpGivenZ (residual K h ψ a) z := by
    simp only [condExpGivenZ, residual]
    rw [← integral_const_mul]
    congr 1
    funext η
    ring
  rw [this, hz, mul_zero]

/-- (ii) is invariant under rescaling of `ψ`. -/
theorem condSecondMomentConst_const_mul {K : Fin n → ℝ} {h : ℝ} {ψ : (Fin n → ℝ) → ℝ}
    {a : ℝ} (c : ℝ) (hii : ResidualCondSecondMomentConst K h ψ a) :
    ResidualCondSecondMomentConst K h (fun z => c * ψ z) a := by
  obtain ⟨C, hC⟩ := hii
  refine ⟨c ^ 2 * C, ?_⟩
  filter_upwards [hC] with z hz
  have : condExpGivenZ (fun z η => residual K h (fun z => c * ψ z) a z η ^ 2) z =
      c ^ 2 * condExpGivenZ (fun z η => residual K h ψ a z η ^ 2) z := by
    simp only [condExpGivenZ, residual]
    rw [← integral_const_mul]
    congr 1
    funext η
    ring
  rw [this, hz]

/-- An a.e. constant output zeroes a row of the covariance. -/
theorem covMatrix_row_eq_zero {ψ : Fin m → (Fin n → ℝ) → ℝ} {j : Fin m} {b : ℝ}
    (hb : ψ j =ᵐ[stdGaussian n] fun _ => b) (k : Fin m) : covMatrix ψ j k = 0 := by
  simp only [covMatrix, Matrix.of_apply]
  rw [integral_congr_ae (g := fun z => b * ψ k z) (hb.mono fun z hz => by rw [hz]),
    integral_congr_ae hb, integral_const_mul]
  simp

/-- Under (H3), no output is a.e. constant. -/
theorem not_ae_const_of_det_ne_zero {ψ : Fin m → (Fin n → ℝ) → ℝ}
    (hdet : (covMatrix ψ).det ≠ 0) (j : Fin m) (b : ℝ) :
    ¬ (ψ j =ᵐ[stdGaussian n] fun _ => b) := fun hb =>
  hdet (Matrix.det_eq_zero_of_row_eq_zero j fun k => covMatrix_row_eq_zero hb k)

theorem eigenvalue_lt_one {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    {α : MultiIndex n} (hα : α ≠ 0) : eigenvalue K h α < 1 := by
  rw [eigenvalue, Real.exp_lt_one_iff]
  have := rate_pos hK hα
  nlinarith

/-- `Var(ψ) > 0` ⟹ `ψ` is not a.e. constant (an a.e. constant function has zero
variance). The variance is written as the diagonal entry of `covMatrix`. -/
theorem not_ae_const_of_var_pos {ψ : (Fin n → ℝ) → ℝ}
    (hvar : 0 < ∫ z, ψ z * ψ z ∂stdGaussian n -
      (∫ z, ψ z ∂stdGaussian n) * ∫ z, ψ z ∂stdGaussian n) (b : ℝ) :
    ¬ (ψ =ᵐ[stdGaussian n] fun _ => b) := fun hb => by
  have h1 : ∫ z, ψ z ∂stdGaussian n = b := by
    rw [integral_congr_ae hb, integral_const]; simp
  have h2 : ∫ z, ψ z * ψ z ∂stdGaussian n = b * b := by
    rw [integral_congr_ae (g := fun _ => b * b) (hb.mono fun z hz => by rw [hz]), integral_const]
    simp
  rw [h1, h2, sub_self] at hvar
  exact lt_irrefl _ hvar

/-- (H3) ⟹ `Var(ψ_j) > 0` for every output (Appendix A.2 (1), "which (H3)
implies"): `Var(ψ_j) = E[(ψ_j − E ψ_j)²] ≥ 0`, and `= 0` would make `ψ_j` a.e.
constant. -/
theorem var_pos_of_det_ne_zero {ψ : Fin m → (Fin n → ℝ) → ℝ}
    (hL2 : ∀ j, MemLp (ψ j) 2 (stdGaussian n)) (hdet : (covMatrix ψ).det ≠ 0) (j : Fin m) :
    0 < covMatrix ψ j j := by
  simp only [covMatrix, Matrix.of_apply]
  set μ := ∫ z, ψ j z ∂stdGaussian n with hμ
  have h1 : Integrable (fun z => ψ j z * ψ j z) (stdGaussian n) := by
    simpa [pow_two] using (hL2 j).integrable_sq
  have h2 : Integrable (ψ j) (stdGaussian n) := (hL2 j).integrable (by norm_num)
  have h3 : Integrable (fun z => 2 * μ * ψ j z) (stdGaussian n) := h2.const_mul (2 * μ)
  have hf : Integrable (fun z => ψ j z * ψ j z - 2 * μ * ψ j z) (stdGaussian n) := h1.sub h3
  have hg : Integrable (fun _ : Fin n → ℝ => μ * μ) (stdGaussian n) := integrable_const _
  have hsq : (fun z => (ψ j z - μ) ^ 2) = fun z => ψ j z * ψ j z - 2 * μ * ψ j z + μ * μ := by
    funext z; ring
  have hint : Integrable (fun z => (ψ j z - μ) ^ 2) (stdGaussian n) := by
    rw [hsq]; exact hf.add hg
  have hexp : ∫ z, (ψ j z - μ) ^ 2 ∂stdGaussian n =
      ∫ z, ψ j z * ψ j z ∂stdGaussian n - μ * μ := by
    rw [hsq, integral_add hf hg, integral_sub h1 h3, integral_const_mul, integral_const, ← hμ]
    simp
    ring
  have hnn : 0 ≤ ∫ z, (ψ j z - μ) ^ 2 ∂stdGaussian n := integral_nonneg fun z => sq_nonneg _
  rw [← hexp]
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (ψ j z - μ)) hint).mp h0.symm
  refine not_ae_const_of_det_ne_zero hdet j μ ?_
  filter_upwards [hae] with z hz
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)

/-- **Derived zero mean, per output**: (i) and "`ψ` is not a.e. constant" give
`E[ψ] = 0` (Appendix A.2 (1) as corrected: `Var(ψ_j) > 0` suffices). -/
theorem integral_eq_zero_of_condMeanZero_of_not_const {K : Fin n → ℝ} (hK : PositiveRates K)
    {h : ℝ} (hh : 0 < h) {ψ : (Fin n → ℝ) → ℝ} {a : ℝ}
    (hψ : MemLp ψ 2 (stdGaussian n)) (hi : ResidualCondMeanZero K h ψ a)
    (hconst : ∀ b : ℝ, ¬ (ψ =ᵐ[stdGaussian n] fun _ => b)) :
    ∫ z, ψ z ∂stdGaussian n = 0 := by
  rw [← hermiteCoeff_zero]
  by_contra hc0
  have heig := eigen_coeff_of_condMeanZero hK hh hψ hi
  -- `a = λ_0 = 1`.
  have ha : a = 1 := by
    have := heig 0
    rw [eigenvalue, rate_zero, mul_zero, Real.exp_zero] at this
    exact (mul_right_cancel₀ hc0 this).symm
  -- All coefficients of index `α ≠ 0` vanish, so `ψ` is a.e. constant.
  have hsupp : ∀ α, hermiteCoeff ψ α ≠ 0 → α ∈ ({0} : Finset (MultiIndex n)) := by
    intro α hα
    by_contra hα0
    have hne : α ≠ 0 := by simpa using hα0
    have := heig α
    rw [ha, one_mul] at this
    have h1 := eigenvalue_lt_one hK hh hne
    have : (eigenvalue K h α - 1) * hermiteCoeff ψ α = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · exact hα h2
  have hc := ae_eq_hermiteSum hψ {0} hsupp
  refine hconst (hermiteCoeff ψ 0) ?_
  filter_upwards [hc] with z hz
  rw [hz, hermiteSum, Finset.sum_singleton, hermiteMulti_zero']
  ring

/-- **Derived zero mean** (note, Appendix A.2): (i) and (H3) give `E[ψ_j] = 0`. -/
theorem integral_eq_zero_of_condMeanZero {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ}
    (hh : 0 < h) {ψ : Fin m → (Fin n → ℝ) → ℝ} {a : ℝ} {j : Fin m}
    (hψ : MemLp (ψ j) 2 (stdGaussian n)) (hi : ResidualCondMeanZero K h (ψ j) a)
    (hdet : (covMatrix ψ).det ≠ 0) : ∫ z, ψ j z ∂stdGaussian n = 0 :=
  integral_eq_zero_of_condMeanZero_of_not_const hK hh hψ hi (not_ae_const_of_det_ne_zero hdet j)

/-- **Reduction of one output to Lemma 1, per output**: under (H1), (i)–(ii) for `ψ`
with `ψ ∈ L⁴` and `ψ` not a.e. constant, `ψ = ⟨q, z⟩` a.e. with `supp(q) ⊆ C_κ`
(non-empty class) and `a = e^{−κ h}`. -/
theorem output_linear_of_not_const {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    {ψ : (Fin n → ℝ) → ℝ} {a : ℝ} (hL4 : MemLp ψ 4 (stdGaussian n))
    (hi : ResidualCondMeanZero K h ψ a) (hii : ResidualCondSecondMomentConst K h ψ a)
    (hconst : ∀ b : ℝ, ¬ (ψ =ᵐ[stdGaussian n] fun _ => b)) :
    ∃ (κ : ℝ) (q : Fin n → ℝ), (timescaleClass K κ).Nonempty ∧
      (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
      (ψ =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧ a = Real.exp (-κ * h) := by
  have hL2 : MemLp ψ 2 (stdGaussian n) := hL4.mono_exponent (by norm_num)
  have hmean := integral_eq_zero_of_condMeanZero_of_not_const hK hh hL2 hi hconst
  set v := ∫ z, ψ z ^ 2 ∂stdGaussian n with hv
  -- Strictly positive second moment.
  have hvpos : 0 < v := by
    have hnn : 0 ≤ v := integral_nonneg fun z => sq_nonneg _
    refine lt_of_le_of_ne hnn fun hv0 => ?_
    have hint : Integrable (fun z => ψ z ^ 2) (stdGaussian n) := hL2.integrable_sq
    have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (ψ z)) hint).mp hv0.symm
    refine hconst 0 ?_
    filter_upwards [hae] with z hz
    simpa using hz
  set s := Real.sqrt v with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
  -- `φ = ψ / s` satisfies the hypotheses of Lemma 1.
  have hφL2 : MemLp (fun z => s⁻¹ * ψ z) 2 (stdGaussian n) := hL2.const_mul _
  have hφmean : ∫ z, s⁻¹ * ψ z ∂stdGaussian n = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hφvar : ∫ z, (s⁻¹ * ψ z) ^ 2 ∂stdGaussian n = 1 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, ← hv, inv_pow, hs, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
  obtain ⟨κ, q', hcls, hsupp, hae, ha⟩ := lemma1 n K h _ hφL2 hφmean hφvar hK hh a
    (condMeanZero_const_mul _ hi) (condSecondMomentConst_const_mul _ hii)
  refine ⟨κ, fun i => s * q' i, hcls, fun i hi' => hsupp i (by
    intro h0; exact hi' (by simp only [h0, mul_zero])), ?_, ha⟩
  filter_upwards [hae] with z hz
  have : ψ z = s * (s⁻¹ * ψ z) := by field_simp
  rw [this, hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Reduction of one output to Lemma 1**: under (H1), (H2), (H3) and `ψ_j ∈ L⁴`,
`ψ_j = ⟨q_j, z⟩` a.e. with `supp(q_j) ⊆ C_{κ_j}` (non-empty class) and
`a_j = e^{−κ_j h}`. -/
theorem output_linear {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    {ψ : Fin m → (Fin n → ℝ) → ℝ} {a : Fin m → ℝ}
    (hL4 : ∀ j, MemLp (ψ j) 4 (stdGaussian n))
    (hH2 : ∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧
      ResidualCondSecondMomentConst K h (ψ j) (a j))
    (hdet : (covMatrix ψ).det ≠ 0) (j : Fin m) :
    ∃ (κ : ℝ) (q : Fin n → ℝ), (timescaleClass K κ).Nonempty ∧
      (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
      (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧ a j = Real.exp (-κ * h) :=
  output_linear_of_not_const hK hh (hL4 j) (hH2 j).1 (hH2 j).2 (not_ae_const_of_det_ne_zero hdet j)

/-- **Appendix A.2, conclusion (1), as corrected**: under (H1), (H2) and
`Var(ψ_j(z)) > 0` (the diagonal entry `covMatrix ψ j j`), the output `ψ_j` is
linear intra-class with `a_j = e^{−κ_j h}`. (H3) implies the variance
hypothesis (`var_pos_of_det_ne_zero`). -/
theorem output_linear_of_var_pos {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    {ψ : Fin m → (Fin n → ℝ) → ℝ} {a : Fin m → ℝ}
    (hL4 : ∀ j, MemLp (ψ j) 4 (stdGaussian n))
    (hH2 : ∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧
      ResidualCondSecondMomentConst K h (ψ j) (a j))
    (j : Fin m) (hvar : 0 < covMatrix ψ j j) :
    ∃ (κ : ℝ) (q : Fin n → ℝ), (timescaleClass K κ).Nonempty ∧
      (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
      (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧ a j = Real.exp (-κ * h) :=
  output_linear_of_not_const hK hh (hL4 j) (hH2 j).1 (hH2 j).2
    (not_ae_const_of_var_pos (by simpa [covMatrix] using hvar))

/-- `E[zᵢ z_{i'}] = δ_{ii'}` under `γ_n`. -/
theorem integral_coord_mul_coord (i i' : Fin n) :
    ∫ z, z i * z i' ∂stdGaussian n = if i = i' then 1 else 0 := by
  have := integral_hermiteMulti_mul (Pi.single i 1 : MultiIndex n) (Pi.single i' 1)
  simp only [hermiteMulti_single_one] at this
  rw [this]
  by_cases h : i = i'
  · simp [h]
  · rw [if_neg (fun h' => h (single_one_injective h')), if_neg h]

theorem coord_mem_polyFun (i : Fin n) : (fun z : Fin n → ℝ => z i) ∈ polyFun n :=
  Algebra.subset_adjoin (Set.mem_range_self i)

/-- For linear outputs, `Cov(ψ(z))` is the Gram matrix of the `q_j`. -/
theorem covMatrix_eq_gram {ψ : Fin m → (Fin n → ℝ) → ℝ} {q : Fin m → Fin n → ℝ}
    (hlin : ∀ j, ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q j i * z i) :
    covMatrix ψ = gram q := by
  ext j k
  have hlinj := hlin j
  have hlink := hlin k
  simp only [covMatrix, gram, Matrix.of_apply]
  have hmean : ∀ l, ∫ z, ψ l z ∂stdGaussian n = 0 := by
    intro l
    rw [integral_congr_ae (hlin l), integral_finset_sum _ fun i _ =>
      (integrable_coord_std i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, integral_coord_std, mul_zero]
  rw [hmean j, hmean k, mul_zero, sub_zero]
  have hprod : (fun z => ψ j z * ψ k z) =ᵐ[stdGaussian n]
      fun z => ∑ i, ∑ i', q j i * q k i' * (z i * z i') := by
    filter_upwards [hlinj, hlink] with z h1 h2
    rw [h1, h2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hint : ∀ i i' : Fin n, Integrable (fun z : Fin n → ℝ => q j i * q k i' * (z i * z i'))
      (stdGaussian n) := fun i i' =>
    (integrable_of_mem_polyFun_mul (coord_mem_polyFun i) (coord_mem_polyFun i')).const_mul _
  rw [integral_congr_ae hprod, integral_finset_sum _ fun i _ => integrable_finset_sum _
    fun i' _ => hint i i']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun i' _ => hint i i']
  simp_rw [integral_const_mul, integral_coord_mul_coord, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end EaLejepa

namespace EaLejepa

open MeasureTheory

/-- **Theorem 2 (H3), proved.** -/
theorem theorem2 : Theorem2Statement := by
  intro n m K h ψ a hL4 hK hh hH2 hdet
  choose κ q hcls hsupp hlin ha using output_linear hK hh hL4 hH2 hdet
  have hgram : covMatrix ψ = gram q := covMatrix_eq_gram hlin
  have hli : LinearIndependent ℝ q := linearIndependent_of_gram_det_ne_zero (hgram ▸ hdet)
  have hsupp' : ∀ j i, q j i ≠ 0 → K i = κ j := fun j i hq => hsupp j i hq
  have hcard := card_class_le hsupp' hli
  refine ⟨κ, q, fun j => ⟨hcls j, hsupp j, hlin j, ha j⟩, hli, hcard,
    card_le_of_linearIndependent hli, fun hmn => ?_⟩
  obtain ⟨π, hπ⟩ := exists_classEquiv hmn hcard
  exact ⟨π, hπ, isUnit_of_linearIndependent hli π,
    fun i i' hq => (hsupp' _ i' hq).trans (hπ i)⟩

/-- **Theorem 2 (H3′), proved.** -/
theorem theorem2_whitened : Theorem2StatementWhitened := by
  intro n m K h ψ a hL4 hK hh hH2 hcov
  have hdet : (covMatrix ψ).det ≠ 0 := by rw [hcov, Matrix.det_one]; exact one_ne_zero
  choose κ q hcls hsupp hlin ha using output_linear hK hh hL4 hH2 hdet
  have hgram : gram q = 1 := (covMatrix_eq_gram hlin).symm.trans hcov
  have hli : LinearIndependent ℝ q :=
    linearIndependent_of_gram_det_ne_zero (by rw [hgram, Matrix.det_one]; exact one_ne_zero)
  have hsupp' : ∀ j i, q j i ≠ 0 → K i = κ j := fun j i hq => hsupp j i hq
  have hcard := card_class_le hsupp' hli
  refine ⟨κ, q, fun j => ⟨hcls j, hsupp j, hlin j, ha j⟩, hli, hcard,
    card_le_of_linearIndependent hli, fun j k _ => orthonormal_of_gram_eq_one hgram j k,
    fun hmn => ?_, fun hmn hKinj => ?_⟩
  · obtain ⟨π, hπ⟩ := exists_classEquiv hmn hcard
    exact ⟨π, hπ, isUnit_of_linearIndependent hli π,
      fun i i' hq => (hsupp' _ i' hq).trans (hπ i),
      block_mem_orthogonalGroup hsupp' hgram π hπ⟩
  · obtain ⟨π, hπ⟩ := exists_classEquiv hmn hcard
    refine ⟨π, fun i => q (π i) i, fun i =>
      (single_sign_of_injective hsupp' hgram π hπ hKinj i).2, fun i => ?_⟩
    filter_upwards [hlin (π i)] with z hz
    rw [hz, Fintype.sum_eq_single i fun i' hi' => by
      rw [(single_sign_of_injective hsupp' hgram π hπ hKinj i).1 i' hi', zero_mul]]

end EaLejepa

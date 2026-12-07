import EaLejepa.Step2

/-!
# EaLejepa.Step3 — step 3 of Lemma 1 (positivity)

Appendix A.1, step 3. For `β` supported on a single coordinate `i`
(`β = m·eᵢ`), only the DIAGONAL contributions matter: for `α, α'` in the
support, `αⱼ = α'ⱼ` (`j ≠ i`) and `⟨α, K⟩ = ⟨α', K⟩` force `α = α'` (since
`Kᵢ > 0`). Hence `d_{m eᵢ} = Σ_α c_α² L(αᵢ, αᵢ, m)`, a sum of terms `≥ 0`
(Hermite linearization with positive coefficients), with no cancellation.
With `L(d, d, 2) = √2·d` and `L(d, d, 4) = d(d−1)√6/2`:
* an `α` in the support with `αᵢ ≥ 1` forces `d_{2eᵢ} > 0`, hence `2Kᵢ = 2κ`;
* an `α` in the support with `αᵢ ≥ 2` also forces `d_{4eᵢ} > 0`, hence
  `4Kᵢ = 2κ`, a contradiction with `Kᵢ = κ > 0`;
* therefore `α ∈ {0,1}ⁿ`, `Kᵢ = κ` on its support, and `⟨α, K⟩ = κ` forces `|α| = 1`.

## Status

| component                                                | status   |
|----------------------------------------------------------|----------|
| expansion `d_β = Σ_{α,α'} c_α c_α' ∏ⱼ L(αⱼ, α'ⱼ, βⱼ)`     | VERIFIED |
| "diagonal only" for `β = m eᵢ`                           | VERIFIED |
| `d_{m eᵢ} = Σ_α c_α² L(αᵢ, αᵢ, m)` (sum of squares)      | VERIFIED |
| **step 3**: support ⊆ `{eᵢ : Kᵢ = κ}`                    | VERIFIED |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

variable {n : ℕ}

/-- `d_β = ⟨(Σ_{α∈F} c_α H_α)², H_β⟩ = Σ_{α,α'∈F} c_α c_α' ∏ⱼ L(αⱼ, α'ⱼ, βⱼ)`. -/
theorem hermiteCoeff_sq_hermiteSum (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ)
    (β : MultiIndex n) :
    hermiteCoeff (fun z => hermiteSum F c z ^ 2) β =
      ∑ α ∈ F, ∑ α' ∈ F, c α * c α' * ∏ j, linCoeff (α j) (α' j) (β j) := by
  have hexp : (fun z => hermiteSum F c z ^ 2 * hermiteMulti β z) = fun z =>
      ∑ α ∈ F, ∑ α' ∈ F, c α * c α' *
        (hermiteMulti α z * hermiteMulti α' z * hermiteMulti β z) := by
    funext z
    rw [hermiteSum, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ => ?_
    ring
  have hint : ∀ α α' : MultiIndex n, Integrable (fun z => c α * c α' *
      (hermiteMulti α z * hermiteMulti α' z * hermiteMulti β z)) (stdGaussian n) :=
    fun α α' => (integrable_of_mem_polyFun (mul_mem (mul_mem (hermiteMulti_mem α)
      (hermiteMulti_mem α')) (hermiteMulti_mem β))).const_mul _
  rw [hermiteCoeff, hexp, integral_finset_sum _ fun α _ => integrable_finset_sum _
    fun α' _ => hint α α']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finset_sum _ fun α' _ => hint α α']
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [integral_const_mul, integral_hermiteMulti_mul_mul]

/-- Two multi-indices of `{⟨α, K⟩ = κ}` that agree outside `i` are equal. -/
theorem eq_of_mem_levelSet_of_eq_off {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ}
    {α α' : MultiIndex n} (hα : α ∈ levelSet K κ) (hα' : α' ∈ levelSet K κ) (i : Fin n)
    (hoff : ∀ j, j ≠ i → α j = α' j) : α = α' := by
  have hsum : rate K α = rate K α' := (show rate K α = κ from hα).trans (show rate K α' = κ from hα').symm
  unfold rate at hsum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hrest : ∑ j ∈ Finset.univ.erase i, (α j : ℝ) * K j =
      ∑ j ∈ Finset.univ.erase i, (α' j : ℝ) * K j :=
    Finset.sum_congr rfl fun j hj => by rw [hoff j (Finset.ne_of_mem_erase hj)]
  rw [hrest] at hsum
  have hi : (α i : ℝ) * K i = α' i * K i := by linarith
  have hi' : α i = α' i := by exact_mod_cast mul_right_cancel₀ (hK i).ne' hi
  funext j
  by_cases hj : j = i
  · rw [hj, hi']
  · exact hoff j hj

/-- "Diagonal only": for `β = m eᵢ` and `α, α'` in `{⟨·, K⟩ = κ}`. -/
theorem prod_linCoeff_single {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ}
    {α α' : MultiIndex n} (hα : α ∈ levelSet K κ) (hα' : α' ∈ levelSet K κ) (i : Fin n)
    (m : ℕ) :
    ∏ j, linCoeff (α j) (α' j) ((Pi.single i m : MultiIndex n) j) =
      if α = α' then linCoeff (α i) (α i) m else 0 := by
  by_cases h : α = α'
  · subst h
    rw [if_pos rfl, Fintype.prod_eq_single i fun j hj => by
      rw [Pi.single_eq_of_ne hj, linCoeff_zero, if_pos rfl]]
    rw [Pi.single_eq_same]
  · rw [if_neg h]
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ α j ≠ α' j := by
      by_contra hcon
      push_neg at hcon
      exact h (eq_of_mem_levelSet_of_eq_off hK hα hα' i hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Pi.single_eq_of_ne hji, linCoeff_zero, if_neg hj])

/-- `d_{m eᵢ} = Σ_{α∈F} c_α² L(αᵢ, αᵢ, m)`: a weighted sum of squares. -/
theorem hermiteCoeff_sq_single {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ}
    (F : Finset (MultiIndex n)) (hF : ∀ α ∈ F, α ∈ levelSet K κ) (c : MultiIndex n → ℝ)
    (i : Fin n) (m : ℕ) :
    hermiteCoeff (fun z => hermiteSum F c z ^ 2) (Pi.single i m) =
      ∑ α ∈ F, c α ^ 2 * linCoeff (α i) (α i) m := by
  rw [hermiteCoeff_sq_hermiteSum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.sum_congr rfl fun α' hα' => by
    rw [prod_linCoeff_single hK (hF α hα) (hF α' hα') i m, mul_ite, mul_zero]]
  rw [Finset.sum_ite_eq, if_pos hα]
  ring

theorem rate_single (K : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    rate K (Pi.single i m) = m * K i := by
  rw [rate, Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj]; simp]
  rw [Pi.single_eq_same]

theorem single_ne_zero (i : Fin n) {m : ℕ} (hm : m ≠ 0) : (Pi.single i m : MultiIndex n) ≠ 0 := by
  intro h
  have := congrFun h i
  rw [Pi.single_eq_same] at this
  exact hm this

/-- **Step 3.** If `F ⊆ {⟨·, K⟩ = κ}`, `κ > 0`, and if (step 2) every `β ≠ 0`
with `d_β ≠ 0` satisfies `⟨β, K⟩ = 2κ`, then every `α ∈ F` with `c_α ≠ 0` is a
basis vector `eᵢ` with `Kᵢ = κ`. -/
theorem step3 {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ} (hκ : 0 < κ)
    (F : Finset (MultiIndex n)) (hF : ∀ α ∈ F, α ∈ levelSet K κ) (c : MultiIndex n → ℝ)
    (hd : ∀ β : MultiIndex n, β ≠ 0 →
      hermiteCoeff (fun z => hermiteSum F c z ^ 2) β ≠ 0 → rate K β = 2 * κ)
    {α : MultiIndex n} (hαF : α ∈ F) (hc : c α ≠ 0) :
    ∃ i, α = Pi.single i 1 ∧ K i = κ := by
  -- d_{m eᵢ} > 0 as soon as some α in the support has `L(αᵢ, αᵢ, m) > 0`.
  have hpos : ∀ (i : Fin n) (m : ℕ), (∀ d, 0 ≤ linCoeff d d m) →
      0 < linCoeff (α i) (α i) m →
      0 < hermiteCoeff (fun z => hermiteSum F c z ^ 2) (Pi.single i m) := by
    intro i m hnn hlt
    rw [hermiteCoeff_sq_single hK F hF c i m]
    exact Finset.sum_pos' (fun α' _ => mul_nonneg (sq_nonneg _) (hnn _))
      ⟨α, hαF, mul_pos (pow_pos (abs_pos.mpr hc) 2 |>.trans_eq (sq_abs _)) hlt⟩
  -- (A) αᵢ ≥ 1 ⟹ Kᵢ = κ (β = 2eᵢ).
  have hA : ∀ i, 1 ≤ α i → K i = κ := by
    intro i hi
    have h2 := hd _ (single_ne_zero i two_ne_zero)
      (hpos i 2 linCoeff_self_two_nonneg (linCoeff_self_two_pos hi)).ne'
    rw [rate_single] at h2
    push_cast at h2
    linarith
  -- (B) αᵢ ≤ 1 (β = 4eᵢ contradicts (A)).
  have hB : ∀ i, α i ≤ 1 := by
    intro i
    by_contra hcon
    push_neg at hcon
    have h4 := hd _ (single_ne_zero i four_ne_zero)
      (hpos i 4 linCoeff_self_four_nonneg (linCoeff_self_four_pos hcon)).ne'
    rw [rate_single, hA i (by omega)] at h4
    push_cast at h4
    linarith
  -- (C) |α| = 1.
  have hterm : ∀ j, (α j : ℝ) * K j = α j * κ := by
    intro j
    rcases Nat.eq_zero_or_pos (α j) with h0 | hpos'
    · simp [h0]
    · rw [hA j hpos']
  have hrate : rate K α = κ := hF α hαF
  have hsumR : (∑ j, (α j : ℝ)) * κ = κ := by
    calc (∑ j, (α j : ℝ)) * κ = ∑ j, (α j : ℝ) * K j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (hterm j).symm
      _ = κ := hrate
  have hsumN : ∑ j, α j = 1 := by
    have : (∑ j, (α j : ℝ)) = 1 := by
      have := mul_right_cancel₀ hκ.ne' (hsumR.trans (one_mul κ).symm)
      exact this
    exact_mod_cast this
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := α)
    (by rw [hsumN]; exact one_ne_zero)
  have hi1 : α i = 1 := le_antisymm (hB i) (Nat.one_le_iff_ne_zero.mpr hi)
  refine ⟨i, ?_, hA i hi1.ge⟩
  funext j
  by_cases hj : j = i
  · rw [hj, hi1, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    have hle : α i + α j ≤ ∑ k, α k := by
      have := Finset.sum_le_sum_of_subset (f := α) (Finset.subset_univ {i, j})
      rwa [Finset.sum_pair (Ne.symm hj)] at this
    omega

end EaLejepa

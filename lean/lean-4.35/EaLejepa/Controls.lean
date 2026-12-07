import EaLejepa.Counterexamples

/-!
# EaLejepa.Controls — checks on the statement of Lemma 1

Three sanity checks, requested by the independent review (milestone 2),
showing that `Lemma1Statement` says something:

* **non-vacuity** (`lemma1_nonvacuous`): all hypotheses are simultaneously
  satisfiable (`n = 1`, `K = 1`, `h = 1`, `ψ = z₀`);
* **(ii) is necessary** (`lemma1_hypothesis_ii_needed`): the statement without
  (ii) is FALSE, witness `ψ = ĥ_2(z₀)`;
* **(i) is necessary** (`lemma1_hypothesis_i_needed`): the statement without
  (i) is FALSE, witness `ψ = sign(z₀)` with `a = 0` (`E[r² ∣ z] = 1`), which
  is not a.e. linear.

The statements `lemma1_nonvacuous` and `lemma1_hypothesis_ii_needed` reproduce
the checks compiled by the independent review.

## Status

| component                         | status                     |
|-----------------------------------|----------------------------|
| non-vacuity                       | VERIFIED (axiom-free)      |
| (ii) necessary                    | VERIFIED (axiom-free)      |
| (i) necessary                     | VERIFIED (axiom-free)      |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

local notation "γ₁" => gaussianReal 0 1

/-- **Non-vacuity**: the hypotheses of Lemma 1 are simultaneously satisfiable. -/
theorem lemma1_nonvacuous :
    ∃ (n : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : (Fin n → ℝ) → ℝ) (a : ℝ),
      MemLp ψ 2 (stdGaussian n) ∧ ∫ z, ψ z ∂stdGaussian n = 0 ∧
      ∫ z, ψ z ^ 2 ∂stdGaussian n = 1 ∧ PositiveRates K ∧ 0 < h ∧
      ResidualCondMeanZero K h ψ a ∧ ResidualCondSecondMomentConst K h ψ a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lemma1_hypotheses_satisfiable (n := 1) (fun _ => 1) 1 0
  exact ⟨1, fun _ => 1, 1, fun z => z 0, _, h1, h2, h3, fun _ => one_pos, one_pos, h4, h5⟩

/-- **(ii) is necessary**: without (ii), the statement is false (`ψ = ĥ_2(z₀)`). -/
theorem lemma1_hypothesis_ii_needed :
    ¬ (∀ (n : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : (Fin n → ℝ) → ℝ),
      MemLp ψ 2 (stdGaussian n) →
      ∫ z, ψ z ∂stdGaussian n = 0 →
      ∫ z, ψ z ^ 2 ∂stdGaussian n = 1 →
      PositiveRates K → 0 < h →
      ∀ a : ℝ, ResidualCondMeanZero K h ψ a →
        ∃ (κ : ℝ) (q : Fin n → ℝ),
          (timescaleClass K κ).Nonempty ∧
          (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
          (ψ =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧
          a = Real.exp (-κ * h)) := by
  intro H
  have hK : PositiveRates (fun _ : Fin 1 => (1 : ℝ)) := fun _ => one_pos
  obtain ⟨hL2, hm, hv, hi, hnot⟩ := counterexample_he2 hK one_pos (0 : Fin 1)
  obtain ⟨κ, q, -, hq, hae, ha⟩ := H 1 _ 1 _ hL2 hm hv hK one_pos _ hi
  have hq' : ∀ i, q i ≠ 0 → (fun _ : Fin 1 => (1 : ℝ)) i = κ := fun i hi => hq i hi
  have hii := (lemma1_converse (K := fun _ : Fin 1 => (1 : ℝ)) (h := 1) q hq').2
  rw [← ha] at hii
  exact hnot _ hi ((condSecondMomentConst_congr hK one_pos hae _).mpr hii)

/-! ### `(i)` is necessary: the witness `sign(z₀)` -/

/-- Sign, with the convention `signFun 0 = 1`. -/
noncomputable def signFun (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signFun_sq (x : ℝ) : signFun x ^ 2 = 1 := by
  unfold signFun
  split_ifs <;> norm_num

theorem measurable_signFun : Measurable signFun :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

theorem abs_signFun_le (x : ℝ) : ‖signFun x‖ ≤ 1 := by
  unfold signFun
  split_ifs <;> norm_num

theorem integral_signFun : ∫ x, signFun x ∂γ₁ = 0 := by
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hint : Integrable signFun γ₁ :=
    Integrable.of_bound measurable_signFun.aestronglyMeasurable 1
      (ae_of_all _ abs_signFun_le)
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hneg : ∫ x, signFun x ∂γ₁ = ∫ x, signFun (-x) ∂γ₁ := by
    conv_lhs => rw [← hmap]
    exact integral_map measurable_neg.aemeasurable
      (by rw [hmap]; exact measurable_signFun.aestronglyMeasurable)
  have hint' : Integrable (fun x => signFun (-x)) γ₁ :=
    Integrable.of_bound (measurable_signFun.comp measurable_neg).aestronglyMeasurable 1
      (ae_of_all _ fun x => abs_signFun_le (-x))
  have hsum : ∫ x, (signFun x + signFun (-x)) ∂γ₁ = 0 := by
    have hae : ∀ᵐ x ∂γ₁, x ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae.mono fun x hx => by
      unfold signFun
      rcases lt_or_gt_of_ne hx with h | h
      · rw [if_neg (not_le.mpr h), if_pos (by linarith)]
        ring
      · rw [if_pos h.le, if_neg (by linarith)]
        ring)]
    simp
  rw [integral_add hint hint', ← hneg] at hsum
  linarith

/-- `sign(z₀)` is not a.e. equal to any linear function `q₀ z₀`. -/
theorem signFun_not_ae_linear (q : Fin 1 → ℝ) :
    ¬ ((fun z : Fin 1 → ℝ => signFun (z 0)) =ᵐ[stdGaussian 1] fun z => ∑ i, q i * z i) := by
  intro hae
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : ∀ᵐ z ∂stdGaussian 1, (q 0 * z 0) ^ 2 = 1 := by
    filter_upwards [hae] with z hz
    simp only [Fin.sum_univ_one] at hz
    rw [← hz, signFun_sq]
  have hmp := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have h2 : ∀ᵐ x ∂γ₁, (q 0 * x) ^ 2 = 1 := by
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact h1
  have hfin : ∀ᵐ x ∂γ₁, x ∉ ({(q 0)⁻¹, -(q 0)⁻¹} : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).mp ((Set.toFinite _).measure_zero _)
  obtain ⟨x, hx1, hx2⟩ := (h2.and hfin).exists
  apply hx2
  have hx1' : (q 0 * x) * (q 0 * x) = 1 := by rw [← sq]; exact hx1
  rcases mul_self_eq_one_iff.mp hx1' with h | h
  · left
    exact eq_inv_of_mul_eq_one_right h
  · right
    have h' : q 0 * -x = 1 := by rw [mul_neg, h, neg_neg]
    show x = -(q 0)⁻¹
    rw [← eq_inv_of_mul_eq_one_right h', neg_neg]

/-- **(i) is necessary**: without (i), the statement is false (`ψ = sign(z₀)`,
`a = 0`: `E[r² ∣ z] = 1`, but `ψ` is not linear). Axiom-free. -/
theorem lemma1_hypothesis_i_needed :
    ¬ (∀ (n : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : (Fin n → ℝ) → ℝ),
      MemLp ψ 2 (stdGaussian n) →
      ∫ z, ψ z ∂stdGaussian n = 0 →
      ∫ z, ψ z ^ 2 ∂stdGaussian n = 1 →
      PositiveRates K → 0 < h →
      ∀ a : ℝ, ResidualCondSecondMomentConst K h ψ a →
        ∃ (κ : ℝ) (q : Fin n → ℝ),
          (timescaleClass K κ).Nonempty ∧
          (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
          (ψ =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧
          a = Real.exp (-κ * h)) := by
  intro H
  have hmeas : Measurable fun z : Fin 1 → ℝ => signFun (z 0) :=
    measurable_signFun.comp (measurable_pi_apply 0)
  have hL2 : MemLp (fun z : Fin 1 → ℝ => signFun (z 0)) 2 (stdGaussian 1) :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z => abs_signFun_le _)
  have hm : ∫ z, signFun (z 0) ∂stdGaussian 1 = 0 := by
    rw [stdGaussian, integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1)
      measurable_signFun.aestronglyMeasurable, integral_signFun]
  have hv : ∫ z, signFun (z 0) ^ 2 ∂stdGaussian 1 = 1 := by
    simp [signFun_sq]
  have hii : ResidualCondSecondMomentConst (fun _ : Fin 1 => (1 : ℝ)) 1
      (fun z => signFun (z 0)) 0 :=
    ⟨1, ae_of_all _ fun z => by simp [condExpGivenZ, residual, signFun_sq]⟩
  obtain ⟨κ, q, -, -, hae, -⟩ :=
    H 1 (fun _ => 1) 1 _ hL2 hm hv (fun _ => one_pos) one_pos 0 hii
  exact signFun_not_ae_linear q hae

end EaLejepa

import EaLejepa.Mehler
import EaLejepa.Lemma1Proof

/-!
# EaLejepa.Counterexamples — sanity-check counterexamples and converse

Checks requested by TASK.md (milestone 2). The note (§3) names this
"interference set" by referring to Appendix F of [KLB26] ("their Appendix
F"); it does not state the witness coefficients below, which are computed
here by Hermite linearization and proved in Lean. The third element of that
set, the product `z_i z_j`, is not treated as a dedicated counterexample (it
is excluded by Lemma 1 itself):

1. `ψ = ĥ_2(z_s)` alone: `E ψ = 0`, `E ψ² = 1`, (i) holds with
   `a = e^{−2K_s h}`, but (ii) fails, and this for EVERY `a` satisfying (i).
   Witness coefficient: `d_{2e_s} = L(2,2,2) = 2√2 ≠ 0` with
   `⟨2e_s, K⟩ = 2K_s ≠ 2κ = 4K_s`.
2. `ψ = (z_f + ĥ_2(z_s))/√2` with `K_f = 2K_s` (`f ≠ s`): same rate
   `κ = K_f = 2K_s` for both terms, so (i) holds with `a = e^{−κh}`,
   but (ii) fails (for every `a` satisfying (i)). Witness coefficient:
   `d_{2e_s} = ½ L(0,0,2) + ½ L(2,2,2) = √2 ≠ 0`.

Converse (note: "The converse is immediate") and non-vacuity: for
`ψ = ⟨q, z⟩` with `supp(q) ⊆ C_κ`, the residual equals `Σᵢ qᵢ √(1−ρᵢ²) ηᵢ`, it
does not depend on `z`, so (i) and (ii) hold with `a = e^{−κh}`. In
particular `ψ = zᵢ` satisfies ALL the hypotheses of Lemma 1: the statement
`Lemma1Statement` is not vacuous.

## Status

| component                                              | status                      |
|--------------------------------------------------------|-----------------------------|
| criterion: `d_β ≠ 0`, `⟨β,K⟩ ≠ 2κ` ⟹ ¬(ii)             | VERIFIED (axiom-free)       |
| uniqueness of `a` under (i)                            | VERIFIED (axiom-free)       |
| counterexample `ĥ_2(z_s)`                              | VERIFIED (axiom-free)       |
| counterexample `(z_f + ĥ_2(z_s))/√2`, `K_f = 2K_s`     | VERIFIED (axiom-free)       |
| converse (intra-class linear ⟹ (i), (ii))              | VERIFIED (axiom-free)       |
| non-vacuity of the hypotheses of Lemma 1 (`ψ = zᵢ`)    | VERIFIED (axiom-free)       |
-/

open MeasureTheory ProbabilityTheory

namespace EaLejepa

local notation "γ₁" => gaussianReal 0 1

variable {n : ℕ}

/-! ### Tools -/

theorem hermiteMulti_single (i : Fin n) (m : ℕ) (z : Fin n → ℝ) :
    hermiteMulti (Pi.single i m) z = normHermite m (z i) := by
  rw [hermiteMulti, Fintype.prod_eq_single i fun j hj => by
    rw [Pi.single_eq_of_ne hj, normHermite_zero]]
  rw [Pi.single_eq_same]

theorem integral_hermiteSum (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ) :
    ∫ z, hermiteSum F c z ∂stdGaussian n = if (0 : MultiIndex n) ∈ F then c 0 else 0 := by
  have := hermiteCoeff_hermiteSum F c 0
  simp only [hermiteCoeff, hermiteMulti_zero', mul_one] at this
  exact this

theorem integral_sq_hermiteSum (F : Finset (MultiIndex n)) (c : MultiIndex n → ℝ) :
    ∫ z, hermiteSum F c z ^ 2 ∂stdGaussian n = ∑ α ∈ F, c α ^ 2 := by
  have := hermiteCoeff_sq_hermiteSum F c 0
  simp only [hermiteCoeff, hermiteMulti_zero', mul_one, Pi.zero_apply, linCoeff_zero,
    Fintype.prod_boole] at this
  rw [this]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp_rw [← funext_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hα, sq]

/-- (i) determines the gain: if `c_α ≠ 0` for some `α ∈ F ⊆ {⟨·,K⟩ = κ}`, every `a`
satisfying (i) equals `e^{−κh}`. -/
theorem gain_eq_of_condMeanZero {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {κ : ℝ} (F : Finset (MultiIndex n)) (hF : ∀ α ∈ F, α ∈ levelSet K κ)
    (c : MultiIndex n → ℝ) {α : MultiIndex n} (hαF : α ∈ F) (hc : c α ≠ 0) {a : ℝ}
    (hi : ResidualCondMeanZero K h (hermiteSum F c) a) : a = Real.exp (-κ * h) := by
  have heig := eigen_coeff_of_condMeanZero hK hh
    (memLp_of_mem_polyFun (hermiteSum_mem_polyFun F c) 2 (by norm_num)) hi α
  rw [hermiteCoeff_hermiteSum, if_pos hαF] at heig
  rw [← mul_right_cancel₀ hc heig, eigenvalue, show rate K α = κ from hF α hαF]
  ring_nf

/-- **Criterion for violating (ii)**: a coefficient `d_β ≠ 0` of `P²` with
`β ≠ 0` and `⟨β, K⟩ ≠ 2κ` rules out (ii), for every `a` satisfying (i). -/
theorem not_condSecondMomentConst {K : Fin n → ℝ} {h : ℝ} (hK : PositiveRates K) (hh : 0 < h)
    {κ : ℝ} (F : Finset (MultiIndex n)) (hF : ∀ α ∈ F, α ∈ levelSet K κ)
    (c : MultiIndex n → ℝ) {α : MultiIndex n} (hαF : α ∈ F) (hc : c α ≠ 0)
    (β : MultiIndex n) (hβ : β ≠ 0)
    (hd : hermiteCoeff (fun z => hermiteSum F c z ^ 2) β ≠ 0) (hrate : rate K β ≠ 2 * κ)
    (a : ℝ) (hi : ResidualCondMeanZero K h (hermiteSum F c) a) :
    ¬ ResidualCondSecondMomentConst K h (hermiteSum F c) a := by
  intro hii
  obtain rfl := gain_eq_of_condMeanZero hK hh F hF c hαF hc hi
  exact hrate (step2_rate hK hh (hermiteSum_mem_polyFun F c) hi hii β hβ hd)

/-! ### Counterexample 1: `ĥ_2(z_s)` alone -/

/-- `ψ = ĥ_2(z_s)`. -/
noncomputable def ceHe2 (s : Fin n) : (Fin n → ℝ) → ℝ := fun z => normHermite 2 (z s)

theorem ceHe2_eq (s : Fin n) :
    ceHe2 s = hermiteSum {Pi.single s 2} (fun _ => 1) := by
  funext z
  simp [ceHe2, hermiteSum, hermiteMulti_single]

/-- **Sanity-check counterexample 1.** `ψ = ĥ_2(z_s)` satisfies the moment
hypotheses of Lemma 1 and (i) with `a = e^{−2K_s h}`, but NO `a` gives (i) and
(ii) simultaneously. -/
theorem counterexample_he2 {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    (s : Fin n) :
    MemLp (ceHe2 s) 2 (stdGaussian n) ∧
    ∫ z, ceHe2 s z ∂stdGaussian n = 0 ∧
    ∫ z, ceHe2 s z ^ 2 ∂stdGaussian n = 1 ∧
    ResidualCondMeanZero K h (ceHe2 s) (Real.exp (-(2 * K s) * h)) ∧
    ∀ a, ResidualCondMeanZero K h (ceHe2 s) a →
      ¬ ResidualCondSecondMomentConst K h (ceHe2 s) a := by
  have hne : (Pi.single s 2 : MultiIndex n) ≠ 0 := single_ne_zero s two_ne_zero
  have hF : ∀ α ∈ ({Pi.single s 2} : Finset (MultiIndex n)), α ∈ levelSet K (2 * K s) := by
    intro α hα
    rw [Finset.mem_singleton.mp hα]
    show rate K _ = _
    rw [rate_single]
    norm_num
  rw [ceHe2_eq]
  refine ⟨memLp_of_mem_polyFun (hermiteSum_mem_polyFun _ _) 2 (by norm_num), ?_, ?_,
    condMeanZero_hermiteSum hK hh _ hF _, fun a hi => ?_⟩
  · rw [integral_hermiteSum, if_neg (by simpa using hne.symm)]
  · rw [integral_sq_hermiteSum]
    simp
  · refine not_condSecondMomentConst hK hh _ hF _ (Finset.mem_singleton_self _) one_ne_zero
      (Pi.single s 2) hne ?_ ?_ a hi
    · rw [hermiteCoeff_sq_single hK _ hF _ s 2]
      simp [Pi.single_eq_same, linCoeff_self_two]
    · rw [rate_single]
      have := hK s
      push_cast
      intro h'
      linarith

/-! ### Counterexample 2: `(z_f + ĥ_2(z_s))/√2` with `K_f = 2K_s` -/

/-- `ψ = (z_f + ĥ_2(z_s))/√2`. -/
noncomputable def ceMix (f s : Fin n) : (Fin n → ℝ) → ℝ :=
  fun z => (z f + normHermite 2 (z s)) / Real.sqrt 2

theorem single_one_ne_single_two {f s : Fin n} (hfs : f ≠ s) :
    (Pi.single f 1 : MultiIndex n) ≠ Pi.single s 2 := by
  intro h
  have := congrFun h f
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hfs] at this
  exact one_ne_zero this

theorem ceMix_eq {f s : Fin n} (hfs : f ≠ s) :
    ceMix f s = hermiteSum {Pi.single f 1, Pi.single s 2} (fun _ => (Real.sqrt 2)⁻¹) := by
  funext z
  rw [hermiteSum, Finset.sum_pair (single_one_ne_single_two hfs), hermiteMulti_single,
    hermiteMulti_single, normHermite_one, ceMix]
  ring

/-- **Sanity-check counterexample 2** (interference from Appendix F of [KLB26]).
With `K_f = 2K_s`, `ψ = (z_f + ĥ_2(z_s))/√2` satisfies the moment hypotheses of
Lemma 1 and (i) with `a = e^{−K_f h}`, but NO `a` gives (i) and (ii). -/
theorem counterexample_mix {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    {f s : Fin n} (hfs : f ≠ s) (hKfs : K f = 2 * K s) :
    MemLp (ceMix f s) 2 (stdGaussian n) ∧
    ∫ z, ceMix f s z ∂stdGaussian n = 0 ∧
    ∫ z, ceMix f s z ^ 2 ∂stdGaussian n = 1 ∧
    ResidualCondMeanZero K h (ceMix f s) (Real.exp (-K f * h)) ∧
    ∀ a, ResidualCondMeanZero K h (ceMix f s) a →
      ¬ ResidualCondSecondMomentConst K h (ceMix f s) a := by
  have hne1 : (Pi.single f 1 : MultiIndex n) ≠ 0 := single_ne_zero f one_ne_zero
  have hne2 : (Pi.single s 2 : MultiIndex n) ≠ 0 := single_ne_zero s two_ne_zero
  have hF : ∀ α ∈ ({Pi.single f 1, Pi.single s 2} : Finset (MultiIndex n)),
      α ∈ levelSet K (K f) := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα
    · show rate K _ = _
      rw [rate_single]
      simp
    · rw [Finset.mem_singleton.mp hα]
      show rate K _ = _
      rw [rate_single, hKfs]
      norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [ceMix_eq hfs]
  refine ⟨memLp_of_mem_polyFun (hermiteSum_mem_polyFun _ _) 2 (by norm_num), ?_, ?_, ?_,
    fun a hi => ?_⟩
  · rw [integral_hermiteSum, if_neg]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne1.symm, hne2.symm⟩
  · rw [integral_sq_hermiteSum, Finset.sum_pair (single_one_ne_single_two hfs), inv_pow, hs2]
    norm_num
  · have := condMeanZero_hermiteSum hK hh _ hF (fun _ => (Real.sqrt 2)⁻¹)
    simpa using this
  · refine not_condSecondMomentConst hK hh _ hF _ (Finset.mem_insert_self _ _)
      (inv_ne_zero (by positivity)) (Pi.single s 2) hne2 ?_ ?_ a hi
    · rw [hermiteCoeff_sq_single hK _ hF _ s 2, Finset.sum_pair (single_one_ne_single_two hfs),
        Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hfs), linCoeff_self_two,
        linCoeff_self_two]
      simp only [Nat.cast_zero, mul_zero, inv_pow, hs2, zero_add]
      norm_num
    · rw [rate_single, hKfs]
      have := hK s
      push_cast
      intro h'
      linarith

/-! ### Converse and non-vacuity -/

/-- `ψ(z) = ⟨q, z⟩`. -/
def linFun (q : Fin n → ℝ) : (Fin n → ℝ) → ℝ := fun z => ∑ i, q i * z i

theorem integrable_coord_std (i : Fin n) : Integrable (fun η : Fin n → ℝ => η i) (stdGaussian n) :=
  integrable_comp_eval (μ := fun _ => gaussianReal 0 1) (f := id)
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl)

theorem integral_coord_std (i : Fin n) : ∫ η, η i ∂stdGaussian n = 0 := by
  have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) (f := id)
    (measurable_id.aestronglyMeasurable)
  simp only [id] at this
  rw [stdGaussian, this, integral_id_gaussianReal]

/-- The residual of an intra-class linear `ψ` does not depend on `z`. -/
theorem residual_linFun {K : Fin n → ℝ} {h κ : ℝ} (q : Fin n → ℝ)
    (hq : ∀ i, q i ≠ 0 → K i = κ) (z η : Fin n → ℝ) :
    residual K h (linFun q) (Real.exp (-κ * h)) z η =
      ∑ i, q i * Real.sqrt (1 - ouCoeff K h i ^ 2) * η i := by
  simp only [residual, linFun, ouStep, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · rw [ouCoeff, hq i hqi]
    ring

/-- **Converse** (note, §3): if `supp(q) ⊆ C_κ`, then `ψ = ⟨q, z⟩` satisfies
(i) and (ii) with `a = e^{−κh}`. Axiom-free. -/
theorem lemma1_converse {K : Fin n → ℝ} {h κ : ℝ} (q : Fin n → ℝ)
    (hq : ∀ i, q i ≠ 0 → K i = κ) :
    ResidualCondMeanZero K h (linFun q) (Real.exp (-κ * h)) ∧
    ResidualCondSecondMomentConst K h (linFun q) (Real.exp (-κ * h)) := by
  constructor
  · refine ae_of_all _ fun z => ?_
    simp only [condExpGivenZ, residual_linFun q hq z]
    rw [integral_finset_sum _ fun i _ => (integrable_coord_std i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, integral_coord_std, mul_zero]
  · refine ⟨∫ η, (∑ i, q i * Real.sqrt (1 - ouCoeff K h i ^ 2) * η i) ^ 2 ∂stdGaussian n,
      ae_of_all _ fun z => ?_⟩
    simp only [condExpGivenZ, residual_linFun q hq z]

/-- **Non-vacuity**: for every `i`, `ψ = zᵢ` satisfies ALL the hypotheses
of Lemma 1 (with `a = e^{−Kᵢ h}`). Axiom-free. -/
theorem lemma1_hypotheses_satisfiable (K : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    MemLp (fun z : Fin n → ℝ => z i) 2 (stdGaussian n) ∧
    ∫ z, z i ∂stdGaussian n = 0 ∧
    ∫ z, z i ^ 2 ∂stdGaussian n = 1 ∧
    ResidualCondMeanZero K h (fun z => z i) (Real.exp (-K i * h)) ∧
    ResidualCondSecondMomentConst K h (fun z => z i) (Real.exp (-K i * h)) := by
  have hlin : (fun z : Fin n → ℝ => z i) = linFun (Pi.single i 1) := by
    funext z
    simp [linFun, Pi.single_apply]
  have hq : ∀ j, (Pi.single i 1 : Fin n → ℝ) j ≠ 0 → K j = K i := by
    intro j hj
    have : j = i := by
      by_contra hji
      exact hj (Pi.single_eq_of_ne hji 1)
    rw [this]
  have hsq : ∫ z, z i ^ 2 ∂stdGaussian n = 1 := by
    have := integral_hermiteMulti_mul (Pi.single i 1 : MultiIndex n) (Pi.single i 1)
    simp only [hermiteMulti_single_one] at this
    simpa [sq] using this
  refine ⟨allLp_coord i 2 (by norm_num), integral_coord_std i, hsq, ?_⟩
  rw [hlin]
  exact lemma1_converse _ hq

end EaLejepa

import EaLejepa.Theorem2Proof

/-!
# EaLejepa.Theorem2Controls — checks on the statement of Theorem 2

* `theorem2_conclusion1_needs_H3`: conclusion (1) "each `ψ_j` linear
  intra-class" is FALSE under (H1)+(H2) alone (witness `ψ ≡ 1`, `a = 1`),
  contrary to the wording "[structure; (H1)+(H2) alone]" of Appendix A.2;
  §4 assumes (H3), and the formalization follows §4;
* `theorem2_H3_needed`: without (H3), the theorem is false (two identical
  copies `ψ_1 = ψ_2 = z₀`: "(H3) is genuinely additional");
* `theorem2_PiS_needs_whitening`: "ψ = ΠSz" is false under (H3) alone
  (witness `ψ = 2 z₀`): its placement under (H3′) is the only true reading;
* `theorem2_hypotheses_satisfiable` (non-vacuity): for every `n`, all rates
  `K > 0` and every `h > 0`, `ψ_j = z_j` (`m = n`) satisfies ALL the
  hypotheses, (H3′) included (hence (H3)): neither statement is vacuous,
  including in the saturated case `m = n`.

## Status

| component                                 | status                   |
|-------------------------------------------|--------------------------|
| conclusion (1) without (H3): false        | VERIFIED                 |
| (H3) necessary                            | VERIFIED                 |
| "ΠSz" requires (H3′)                      | VERIFIED                 |
| non-vacuity of hypotheses (H1)–(H3′)      | VERIFIED                 |
-/

namespace EaLejepa

open MeasureTheory

/-- **Check (Appendix A.2, conclusion (1))**: the structure "each `ψ_j` is
linear intra-class, `a_j = e^{−κ_j h}`" is FALSE under (H1)+(H2) alone,
contrary to the wording "(H1)+(H2) alone" of Appendix A.2: witness
`ψ ≡ 1`, `a = 1` (the residual is zero). §4 of the note, which assumes (H3), is
correct; the formalization follows §4. -/
theorem theorem2_conclusion1_needs_H3 :
    ¬ (∀ (n m : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ) (a : Fin m → ℝ),
      (∀ j, MemLp (ψ j) 4 (stdGaussian n)) →
      PositiveRates K →
      0 < h →
      (∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧
        ResidualCondSecondMomentConst K h (ψ j) (a j)) →
      ∀ j, ∃ (κ : ℝ) (q : Fin n → ℝ), (timescaleClass K κ).Nonempty ∧
        (∀ i, q i ≠ 0 → i ∈ timescaleClass K κ) ∧
        (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q i * z i) ∧ a j = Real.exp (-κ * h)) := by
  intro H
  have hH2 : ∀ _ : Fin 1, ResidualCondMeanZero (fun _ : Fin 1 => (1 : ℝ)) 1
      (fun (_ : Fin 1 → ℝ) => (1 : ℝ)) 1 ∧
      ResidualCondSecondMomentConst (fun _ : Fin 1 => (1 : ℝ)) 1
      (fun (_ : Fin 1 → ℝ) => (1 : ℝ)) 1 := by
    intro _
    refine ⟨ae_of_all _ fun z => ?_, ⟨0, ae_of_all _ fun z => ?_⟩⟩ <;>
      simp [condExpGivenZ, residual]
  obtain ⟨κ, q, -, -, hae, -⟩ := H 1 1 (fun _ => 1) 1 (fun _ _ => 1) 1
    (fun _ => memLp_const 1) (fun _ => one_pos) one_pos hH2 0
  have h1 : ∫ z, (1 : ℝ) ∂stdGaussian 1 = ∫ z, ∑ i, q i * z i ∂stdGaussian 1 :=
    integral_congr_ae hae
  rw [integral_finset_sum _ fun i _ => (integrable_coord_std i).const_mul _] at h1
  simp [integral_const_mul, integral_coord_std] at h1

/-- **Check: (H3) is necessary** (note, §4: "(H3) is genuinely
additional"). Without (H3), the statement is false: two identical copies
`ψ_1 = ψ_2 = z₀` (`n = 1`, `m = 2`) satisfy (H1)–(H2) but `m ≤ n` fails. -/
theorem theorem2_H3_needed :
    ¬ (∀ (n m : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ) (a : Fin m → ℝ),
      (∀ j, MemLp (ψ j) 4 (stdGaussian n)) →
      PositiveRates K →
      0 < h →
      (∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧
        ResidualCondSecondMomentConst K h (ψ j) (a j)) →
      ∃ (κ : Fin m → ℝ) (q : Fin m → Fin n → ℝ),
        (∀ j, (timescaleClass K (κ j)).Nonempty ∧
          (∀ i, q j i ≠ 0 → i ∈ timescaleClass K (κ j)) ∧
          (ψ j =ᵐ[stdGaussian n] fun z => ∑ i, q j i * z i) ∧
          a j = Real.exp (-κ j * h)) ∧
        LinearIndependent ℝ q ∧
        (∀ c : ℝ, Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c}) ∧
        m ≤ n ∧
        (m = n → ∃ π : Fin n ≃ Fin m,
          (∀ i, κ (π i) = K i) ∧
          IsUnit (Matrix.of fun i i' => q (π i) i') ∧
          (∀ i i', q (π i) i' ≠ 0 → K i' = K i))) := by
  intro H
  have hlin : (fun z : Fin 1 → ℝ => z 0) = linFun (fun _ : Fin 1 => (1 : ℝ)) := by
    funext z
    simp [linFun]
  have hconv := lemma1_converse (K := fun _ : Fin 1 => (1 : ℝ)) (h := 1) (κ := 1)
    (fun _ => 1) (fun _ _ => rfl)
  rw [← hlin] at hconv
  obtain ⟨-, -, -, -, -, hmn, -⟩ := H 1 2 (fun _ => 1) 1 (fun _ z => z 0)
    (fun _ => Real.exp (-1 * 1)) (fun _ => allLp_coord 0 4 (by norm_num))
    (fun _ => one_pos) one_pos (fun _ => hconv)
  omega

/-- **Check: "ψ = ΠSz" requires (H3′).** Under (H3) alone, `m = n` and
distinct rates, the "permutation and signs" conclusion is false: witness
`ψ = 2 z₀` (`Cov = 4`, invertible). The formalization therefore places this
point under (H3′), as Appendix A.2 says ("(H3′) is required only … to pass from
"Q invertible" to "ΠS""). -/
theorem theorem2_PiS_needs_whitening :
    ¬ (∀ (n m : ℕ) (K : Fin n → ℝ) (h : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ) (a : Fin m → ℝ),
      (∀ j, MemLp (ψ j) 4 (stdGaussian n)) →
      PositiveRates K →
      0 < h →
      (∀ j, ResidualCondMeanZero K h (ψ j) (a j) ∧
        ResidualCondSecondMomentConst K h (ψ j) (a j)) →
      (covMatrix ψ).det ≠ 0 →
      m = n → Function.Injective K →
      ∃ (π : Fin n ≃ Fin m) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, ψ (π i) =ᵐ[stdGaussian n] fun z => s i * z i) := by
  intro H
  have hlin : (fun z : Fin 1 → ℝ => 2 * z 0) = linFun (fun _ : Fin 1 => (2 : ℝ)) := by
    funext z
    simp [linFun]
  have hconv := lemma1_converse (K := fun _ : Fin 1 => (1 : ℝ)) (h := 1) (κ := 1)
    (fun _ => 2) (fun _ _ => rfl)
  rw [← hlin] at hconv
  have hcov : covMatrix (fun (_ : Fin 1) (z : Fin 1 → ℝ) => 2 * z 0) =
      gram (fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) :=
    covMatrix_eq_gram fun _ => ae_of_all _ fun z => by simp
  have hdet : (covMatrix (fun (_ : Fin 1) (z : Fin 1 → ℝ) => 2 * z 0)).det ≠ 0 := by
    rw [hcov]
    simp [gram, Matrix.det_unique]
  obtain ⟨π, s, hs, hae⟩ := H 1 1 (fun _ => 1) 1 (fun _ z => 2 * z 0)
    (fun _ => Real.exp (-1 * 1))
    (fun _ => (allLp_coord 0 4 (by norm_num)).const_mul 2) (fun _ => one_pos) one_pos
    (fun _ => hconv) hdet rfl (fun _ _ _ => Subsingleton.elim _ _)
  have h0 := hae 0
  have hsq : ∫ z, (2 * z 0) ^ 2 ∂stdGaussian 1 = ∫ z, (s 0 * z 0) ^ 2 ∂stdGaussian 1 :=
    integral_congr_ae (h0.mono fun z hz => by
      have hz' : 2 * z 0 = s 0 * z 0 := by simpa using hz
      show (2 * z 0) ^ 2 = (s 0 * z 0) ^ 2
      rw [hz'])
  have hz2 : ∫ z, z 0 ^ 2 ∂stdGaussian 1 = 1 := by
    simpa [sq] using integral_coord_mul_coord (0 : Fin 1) 0
  simp_rw [mul_pow] at hsq
  rw [integral_const_mul, integral_const_mul, hz2] at hsq
  rcases hs 0 with h1 | h1 <;> rw [h1] at hsq <;> norm_num at hsq

/-- **Non-vacuity of Theorem 2**: for every `n`, all rates `K > 0` and every
`h > 0`, the outputs `ψ_j(z) = z_j` (`m = n`), with `a_j = e^{−K_j h}`,
satisfy all the hypotheses, (H3′) included, hence (H3). Axiom-free. -/
theorem theorem2_hypotheses_satisfiable (n : ℕ) (K : Fin n → ℝ) (hK : PositiveRates K)
    (h : ℝ) (hh : 0 < h) :
    (∀ j : Fin n, MemLp (fun z : Fin n → ℝ => z j) 4 (stdGaussian n)) ∧
    PositiveRates K ∧ 0 < h ∧
    (∀ j : Fin n, ResidualCondMeanZero K h (fun z => z j) (Real.exp (-K j * h)) ∧
      ResidualCondSecondMomentConst K h (fun z => z j) (Real.exp (-K j * h))) ∧
    covMatrix (fun (j : Fin n) (z : Fin n → ℝ) => z j) = 1 ∧
    (covMatrix (fun (j : Fin n) (z : Fin n → ℝ) => z j)).det ≠ 0 := by
  have hlin : ∀ j : Fin n, (fun z : Fin n → ℝ => z j) = linFun (Pi.single j 1) := by
    intro j
    funext z
    simp [linFun, Pi.single_apply]
  have hcov : covMatrix (fun (j : Fin n) (z : Fin n → ℝ) => z j) = 1 := by
    rw [covMatrix_eq_gram (q := fun j => (Pi.single j 1 : Fin n → ℝ))
      (fun j => ae_of_all _ fun z => by simp [Pi.single_apply])]
    ext j k
    simp [gram, Pi.single_apply, Matrix.one_apply, eq_comm]
  refine ⟨fun j => allLp_coord j 4 (by norm_num), hK, hh, fun j => ?_, hcov,
    by rw [hcov, Matrix.det_one]; exact one_ne_zero⟩
  rw [hlin j]
  refine lemma1_converse (Pi.single j 1) fun i hi => ?_
  have : i = j := by
    by_contra hij
    exact hi (Pi.single_eq_of_ne hij 1)
  rw [this]

end EaLejepa

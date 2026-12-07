import EaLejepa.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice

/-!
# EaLejepa.Step1Coeff — step 1 of Lemma 1 at the level of coefficients

Appendix A.1, step 1, after translating (i) into `c_α (λ_α − a) = 0`:
the support of the coefficients is contained in a single level set
`{α : ⟨α, K⟩ = κ}`, with `κ > 0` and `a = e^{−κh}`; this set is finite
when all `K_i` are `> 0`.

No project-specific axiom: this whole file depends only on the standard
axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).

## Status

| component                                         | status   |
|---------------------------------------------------|----------|
| `⟨α, K⟩ ≥ 0`, `> 0` if `α ≠ 0` (under (H1))       | VERIFIED |
| `λ_α = λ_β ⟹ ⟨α, K⟩ = ⟨β, K⟩` (`h ≠ 0`)          | VERIFIED |
| `αᵢ ≤ ⌊κ/Kᵢ⌋` on `{⟨α, K⟩ = κ}`                   | VERIFIED |
| finiteness of `{⟨α, K⟩ = κ}` under (H1)           | VERIFIED |
| step 1 (coefficients): support, `κ > 0`, `a`      | VERIFIED |
| `κ = −(ln a)/h`, support ⊆ `E_a`, `E_a` finite    | VERIFIED |
-/

namespace EaLejepa

variable {n : ℕ}

theorem rate_nonneg {K : Fin n → ℝ} (hK : PositiveRates K) (α : MultiIndex n) :
    0 ≤ rate K α :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK i).le

/-- Under (H1), `⟨α, K⟩ > 0` as soon as `α ≠ 0`. -/
theorem rate_pos {K : Fin n → ℝ} (hK : PositiveRates K) {α : MultiIndex n} (hα : α ≠ 0) :
    0 < rate K α := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hα (funext h)
  have hpos : 0 < (α i : ℝ) * K i :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (hK i)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => (α j : ℝ) * K j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hK j).le) (Finset.mem_univ i))

theorem rate_zero (K : Fin n → ℝ) : rate K 0 = 0 := by
  simp [rate]

/-- `λ_α` depends on `α` only through `⟨α, K⟩`, and injectively so (`h ≠ 0`). -/
theorem rate_eq_of_eigenvalue_eq {K : Fin n → ℝ} {h : ℝ} (hh : h ≠ 0) {α β : MultiIndex n}
    (heq : eigenvalue K h α = eigenvalue K h β) : rate K α = rate K β := by
  unfold eigenvalue at heq
  have := Real.exp_injective heq
  have h2 : h * rate K α = h * rate K β := by linarith
  exact mul_left_cancel₀ hh h2

/-- On `{⟨α, K⟩ = κ}`, each coordinate is bounded: `αᵢ Kᵢ ≤ κ`. -/
theorem coord_mul_le_of_mem_levelSet {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ}
    {α : MultiIndex n} (hα : α ∈ levelSet K κ) (i : Fin n) : (α i : ℝ) * K i ≤ κ := by
  have hα' : rate K α = κ := hα
  rw [← hα']
  exact Finset.single_le_sum (f := fun j => (α j : ℝ) * K j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hK j).le) (Finset.mem_univ i)

/-- `αᵢ ≤ ⌊κ / Kᵢ⌋` on `{⟨α, K⟩ = κ}` (Appendix A.1, finiteness paragraph). -/
theorem coord_le_floor_of_mem_levelSet {K : Fin n → ℝ} (hK : PositiveRates K) {κ : ℝ}
    {α : MultiIndex n} (hα : α ∈ levelSet K κ) (i : Fin n) : α i ≤ ⌊κ / K i⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (hK i)]
  exact coord_mul_le_of_mem_levelSet hK hα i

/-- `{⟨α, K⟩ = κ}` is contained in the box `∏ᵢ [0, ⌊κ/Kᵢ⌋]`. -/
theorem levelSet_subset_pi {K : Fin n → ℝ} (hK : PositiveRates K) (κ : ℝ) :
    levelSet K κ ⊆ Set.pi Set.univ (fun i => Set.Iic ⌊κ / K i⌋₊) :=
  fun _ hα i _ => coord_le_floor_of_mem_levelSet hK hα i

/-- **Finiteness**: under (H1), `{α : ⟨α, K⟩ = κ}` is finite for every `κ`. -/
theorem levelSet_finite {K : Fin n → ℝ} (hK : PositiveRates K) (κ : ℝ) :
    (levelSet K κ).Finite :=
  (Set.Finite.pi fun _ => Set.finite_Iic _).subset (levelSet_subset_pi hK κ)

/-- **Step 1, coefficient level.** If `λ_α c_α = a c_α` for all `α`
(translation of (i)) and some coefficient of index `α ≠ 0` is non-zero, then
there exists `κ > 0` with `a = e^{−κh}` and every `α` in the support satisfies `⟨α, K⟩ = κ`. -/
theorem step1_coeff {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    (c : MultiIndex n → ℝ) (a : ℝ) (heig : ∀ α, eigenvalue K h α * c α = a * c α)
    (hne : ∃ α, α ≠ 0 ∧ c α ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ a = Real.exp (-κ * h) ∧ ∀ α, c α ≠ 0 → α ∈ levelSet K κ := by
  obtain ⟨α₀, hα₀, hc₀⟩ := hne
  have ha : a = eigenvalue K h α₀ := (mul_right_cancel₀ hc₀ (heig α₀)).symm
  refine ⟨rate K α₀, rate_pos hK hα₀, ?_, ?_⟩
  · rw [ha, eigenvalue]
    ring_nf
  · intro α hc
    have hlam : eigenvalue K h α = a := mul_right_cancel₀ hc (heig α)
    exact rate_eq_of_eigenvalue_eq hh.ne' (hlam.trans ha)

/-- `κ = −(ln a)/h` when `a = e^{−κh}` and `h ≠ 0`. -/
theorem rateOfGain_of_eq_exp {h κ a : ℝ} (hh : h ≠ 0) (ha : a = Real.exp (-κ * h)) :
    rateOfGain h a = κ := by
  rw [rateOfGain, ha, Real.log_exp]
  field_simp

/-- **Step 1, coefficient level, form of the note**: `κ = −(ln a)/h > 0`,
`a = e^{−κh} ∈ (0,1)`, support of the coefficients in `E_a`, and `E_a` finite. -/
theorem step1_coeff_eigenSupport {K : Fin n → ℝ} (hK : PositiveRates K) {h : ℝ} (hh : 0 < h)
    (c : MultiIndex n → ℝ) (a : ℝ) (heig : ∀ α, eigenvalue K h α * c α = a * c α)
    (hne : ∃ α, α ≠ 0 ∧ c α ≠ 0) :
    0 < rateOfGain h a ∧ a = Real.exp (-rateOfGain h a * h) ∧ 0 < a ∧ a < 1 ∧
      (∀ α, c α ≠ 0 → α ∈ eigenSupport K h a) ∧ (eigenSupport K h a).Finite := by
  obtain ⟨κ, hκ, ha, hsupp⟩ := step1_coeff hK hh c a heig hne
  have hrg : rateOfGain h a = κ := rateOfGain_of_eq_exp hh.ne' ha
  refine ⟨hrg ▸ hκ, hrg ▸ ha, ha ▸ Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [ha, Real.exp_lt_one_iff]
    nlinarith
  · intro α hc
    simp only [eigenSupport, hrg]
    exact hsupp α hc
  · exact levelSet_finite hK _

end EaLejepa

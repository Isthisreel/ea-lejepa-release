import EaLejepa.Hermite1D

/-!
# Polynomial moments from Hermite coefficients

The one-dimensional Hermite recurrence implies that multiplication by any
coordinate preserves the real span of the multivariate Hermite family.
Consequently every polynomial function lies in that span.
-/

open MeasureTheory Polynomial

namespace EaLejepa

variable {n : ℕ}

private noncomputable def hermiteSpan (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range (hermiteMulti (n := n)))

private theorem hermiteMulti_mem_span (α : MultiIndex n) :
    hermiteMulti α ∈ hermiteSpan n :=
  Submodule.subset_span (Set.mem_range_self α)

private theorem eval_He_recurrence (k : ℕ) (x : ℝ) :
    x * (He k).eval x = (He (k + 1)).eval x + (k : ℝ) * (He (k - 1)).eval x := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (He_succ k)
  simp only [eval_sub, eval_mul, eval_X] at h
  have hd : (derivative (He k)).eval x = (k : ℝ) * (He (k - 1)).eval x := by
    cases k with
    | zero => simp [He_zero]
    | succ k =>
      rw [derivative_He_succ k]
      simp
  rw [hd] at h
  linarith

private theorem coord_mul_normHermite (k : ℕ) (x : ℝ) :
    x * normHermite k x =
      (Real.sqrt ((k + 1).factorial) / Real.sqrt (k.factorial)) * normHermite (k + 1) x +
      ((k : ℝ) * Real.sqrt ((k - 1).factorial) / Real.sqrt (k.factorial)) *
        normHermite (k - 1) x := by
  simp only [normHermite_eq]
  calc
    x * ((He k).eval x / Real.sqrt (k.factorial)) =
        (x * (He k).eval x) / Real.sqrt (k.factorial) := by ring
    _ = ((He (k + 1)).eval x + (k : ℝ) * (He (k - 1)).eval x) /
        Real.sqrt (k.factorial) := by rw [eval_He_recurrence]
    _ = _ := by
      field_simp [(sqrt_factorial_pos k).ne', (sqrt_factorial_pos (k + 1)).ne',
        (sqrt_factorial_pos (k - 1)).ne']

private theorem hermiteMulti_update (α : MultiIndex n) (i : Fin n) (a : ℕ)
    (z : Fin n → ℝ) :
    hermiteMulti (Function.update α i a) z =
      normHermite a (z i) * ∏ j ∈ Finset.univ.erase i, normHermite (α j) (z j) := by
  rw [hermiteMulti, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem coord_mul_hermiteMulti_mem_span (i : Fin n) (α : MultiIndex n) :
    coord i * hermiteMulti α ∈ hermiteSpan n := by
  let k := α i
  let c := Real.sqrt ((k + 1).factorial) / Real.sqrt (k.factorial)
  let d := (k : ℝ) * Real.sqrt ((k - 1).factorial) / Real.sqrt (k.factorial)
  have hx : coord i * hermiteMulti α =
      c • hermiteMulti (Function.update α i (k + 1)) +
        d • hermiteMulti (Function.update α i (k - 1)) := by
    funext z
    have hbase : hermiteMulti α z =
        normHermite k (z i) * ∏ j ∈ Finset.univ.erase i, normHermite (α j) (z j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    simp only [coord, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hermiteMulti_update]
    rw [hbase, ← mul_assoc, coord_mul_normHermite]
    dsimp only [c, d]
    ring
  rw [hx]
  exact (hermiteSpan n).add_mem
    ((hermiteSpan n).smul_mem c (hermiteMulti_mem_span _))
    ((hermiteSpan n).smul_mem d (hermiteMulti_mem_span _))

private theorem coord_mul_mem_hermiteSpan (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ hermiteSpan n) : coord i * f ∈ hermiteSpan n := by
  let mulCoord : ((Fin n → ℝ) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) :=
    { toFun := fun g => coord i * g
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := by
        intro c g
        funext z
        simp only [RingHom.id_apply, coord, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  have hle : hermiteSpan n ≤ (hermiteSpan n).comap mulCoord := by
    change Submodule.span ℝ (Set.range (hermiteMulti (n := n))) ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    exact coord_mul_hermiteMulti_mem_span i α
  exact hle hf

private theorem mul_mem_hermiteSpan_of_mem_polyFun {p : (Fin n → ℝ) → ℝ}
    (hp : p ∈ polyFun n) :
    ∀ {f : (Fin n → ℝ) → ℝ}, f ∈ hermiteSpan n → p * f ∈ hermiteSpan n := by
  unfold polyFun at hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    intro f hf
    exact coord_mul_mem_hermiteSpan i hf
  | algebraMap c =>
    intro f hf
    rw [← Algebra.smul_def]
    exact (hermiteSpan n).smul_mem c hf
  | add p q _ _ hp hq =>
    intro f hf
    rw [add_mul]
    exact (hermiteSpan n).add_mem (hp hf) (hq hf)
  | mul p q _ _ hp hq =>
    intro f hf
    rw [mul_assoc]
    exact hp (hq hf)

private theorem mem_hermiteSpan_of_mem_polyFun {p : (Fin n → ℝ) → ℝ}
    (hp : p ∈ polyFun n) : p ∈ hermiteSpan n := by
  have hone : (1 : (Fin n → ℝ) → ℝ) ∈ hermiteSpan n := by
    have hz : hermiteMulti (0 : MultiIndex n) = 1 := by
      funext z
      simp [hermiteMulti, normHermite_eq, He_zero]
    rw [← hz]
    exact hermiteMulti_mem_span 0
  simpa only [mul_one] using mul_mem_hermiteSpan_of_mem_polyFun hp hone

private noncomputable def zeroMoments (ψ : (Fin n → ℝ) → ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {p | Integrable (fun z => ψ z * p z) (stdGaussian n) ∧
    (∫ z, ψ z * p z ∂stdGaussian n) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change Integrable (fun z => ψ z * p z) (stdGaussian n) ∧
      (∫ z, ψ z * p z ∂stdGaussian n) = 0 at hp
    change Integrable (fun z => ψ z * q z) (stdGaussian n) ∧
      (∫ z, ψ z * q z ∂stdGaussian n) = 0 at hq
    change Integrable (fun z => ψ z * (p + q) z) (stdGaussian n) ∧
      (∫ z, ψ z * (p + q) z ∂stdGaussian n) = 0
    simp only [Pi.add_apply, mul_add]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]⟩
  smul_mem' := by
    intro c p hp
    change Integrable (fun z => ψ z * p z) (stdGaussian n) ∧
      (∫ z, ψ z * p z ∂stdGaussian n) = 0 at hp
    change Integrable (fun z => ψ z * (c • p) z) (stdGaussian n) ∧
      (∫ z, ψ z * (c • p) z ∂stdGaussian n) = 0
    have hmul : (fun z => ψ z * (c • p) z) = fun z => c * (ψ z * p z) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    exact ⟨hp.1.const_mul c, by rw [integral_const_mul, hp.2, mul_zero]⟩

/-- The vanishing of all Hermite coefficients implies orthogonality to
every polynomial function. -/
theorem integral_mul_eq_zero_of_mem_polyFun {ψ p : (Fin n → ℝ) → ℝ}
    (hψ : MemLp ψ 2 (stdGaussian n))
    (hc : ∀ α : MultiIndex n, hermiteCoeff ψ α = 0) (hp : p ∈ polyFun n) :
    (∫ z, ψ z * p z ∂stdGaussian n) = 0 := by
  have hle : hermiteSpan n ≤ zeroMoments ψ := by
    change Submodule.span ℝ (Set.range (hermiteMulti (n := n))) ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨hψ.integrable_mul (memLp_of_mem_polyFun (hermiteMulti_mem α) 2 (by norm_num)), hc α⟩
  have hz : Integrable (fun z => ψ z * p z) (stdGaussian n) ∧
      (∫ z, ψ z * p z ∂stdGaussian n) = 0 := hle (mem_hermiteSpan_of_mem_polyFun hp)
  exact hz.2

/-- Evaluate a linear form from its values on the coordinate vectors. -/
theorem linearForm_apply_eq_sum (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ) :
    ℓ z = ∑ i, ℓ (Pi.single i 1) * z i := by
  classical
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have hz : (∑ i, z i • e i) = z := by
    funext j
    simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  calc
    ℓ z = ℓ (∑ i, z i • e i) := congrArg ℓ hz.symm
    _ = _ := by simp [e, map_sum, smul_eq_mul, mul_comm]

/-- A linear form on the coordinate space is a polynomial function. -/
theorem linearForm_mem_polyFun (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (fun z => ℓ z) ∈ polyFun n := by
  have hcoord (i : Fin n) : coord i ∈ polyFun n :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  have h : (fun z => ℓ z) = ∑ i, ℓ (Pi.single i 1) • coord i := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coord] using
      linearForm_apply_eq_sum ℓ z
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hcoord i) _

/-- All polynomial moments along a linear form vanish if all Hermite
coefficients vanish. -/
theorem integral_mul_linearForm_pow_eq_zero {ψ : (Fin n → ℝ) → ℝ}
    (hψ : MemLp ψ 2 (stdGaussian n))
    (hc : ∀ α : MultiIndex n, hermiteCoeff ψ α = 0)
    (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) :
    (∫ z, ψ z * (ℓ z) ^ k ∂stdGaussian n) = 0 :=
  integral_mul_eq_zero_of_mem_polyFun hψ hc (pow_mem (linearForm_mem_polyFun ℓ) k)

end EaLejepa

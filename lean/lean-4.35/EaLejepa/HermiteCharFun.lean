import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.MetricSpace.CauSeqFilter

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace EaLejepa

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] {μ : Measure E} {f : E → ℝ}

private theorem integral_weighted_complexExp_eq_zero (hf : Integrable f μ)
    (L : StrongDual ℝ E)
    (hdom : Integrable (fun x ↦ |f x| * Real.exp |L x|) μ)
    (hmom : ∀ k : ℕ, (∫ x, f x * L x ^ k ∂μ) = 0) :
    (∫ x, (f x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I) ∂μ) = 0 := by
  let z (x : E) : ℂ := (L x : ℂ) * Complex.I
  let coeff (k : ℕ) (x : E) : ℂ := (f x : ℂ) * (z x ^ k / (k.factorial : ℂ))
  let partialSum (n : ℕ) (x : E) : ℂ := ∑ k ∈ Finset.range n, coeff k x
  have hzmeas : AEStronglyMeasurable z μ := by
    exact (Complex.continuous_ofReal.comp L.continuous).aestronglyMeasurable.mul
      aestronglyMeasurable_const
  have hcoeff_meas (k : ℕ) : AEStronglyMeasurable (coeff k) μ := by
    have hfcomplex : Integrable (fun x ↦ (f x : ℂ)) μ := hf.ofReal
    simp only [coeff, div_eq_mul_inv]
    exact hfcomplex.aestronglyMeasurable.mul
      ((hzmeas.pow k).mul aestronglyMeasurable_const)
  have hcoeff_norm (k : ℕ) (x : E) :
      ‖coeff k x‖ = |f x| * (|L x| ^ k / (k.factorial : ℝ)) := by
    simp [coeff, z, norm_pow, Real.norm_eq_abs]
  have hcoeff_int (k : ℕ) : Integrable (coeff k) μ := by
    refine hdom.mono' (hcoeff_meas k) (ae_of_all _ fun x ↦ ?_)
    rw [hcoeff_norm]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp |L x| (abs_nonneg _) k)
      (abs_nonneg _)
  have hcoeff_zero (k : ℕ) : (∫ x, coeff k x ∂μ) = 0 := by
    have hfactor : coeff k = fun x ↦
        ((f x * L x ^ k : ℝ) : ℂ) * (Complex.I ^ k / (k.factorial : ℂ)) := by
      funext x
      simp only [coeff, z, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, div_eq_mul_inv]
      ac_rfl
    rw [hfactor, integral_mul_const, integral_complex_ofReal, hmom]
    simp
  have hpartial_zero (n : ℕ) : (∫ x, partialSum n x ∂μ) = 0 := by
    simp only [partialSum, integral_finset_sum _ (fun k _ ↦ hcoeff_int k), hcoeff_zero,
      Finset.sum_const_zero]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ partialSum n x) atTop
      (𝓝 ((f x : ℂ) * Complex.exp (z x))) := by
    refine ae_of_all _ fun x ↦ ?_
    have hexp : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, z x ^ k / (k.factorial : ℂ))
        atTop (𝓝 (Complex.exp (z x))) := by
      rw [Complex.exp]
      exact (Complex.exp' (z x)).tendsto_limit
    have hconst : Tendsto (fun _ : ℕ ↦ (f x : ℂ)) atTop (𝓝 (f x : ℂ)) :=
      tendsto_const_nhds
    simpa only [partialSum, coeff, Finset.mul_sum] using hconst.mul hexp
  have hpartial_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖partialSum n x‖ ≤ |f x| * Real.exp |L x| := by
    refine ae_of_all _ fun x ↦ ?_
    calc
      ‖partialSum n x‖ ≤ ∑ k ∈ Finset.range n, ‖coeff k x‖ := norm_sum_le _ _
      _ = |f x| * (∑ k ∈ Finset.range n, |L x| ^ k / (k.factorial : ℝ)) := by
        simp only [hcoeff_norm, Finset.mul_sum]
      _ ≤ |f x| * Real.exp |L x| :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg _) n) (abs_nonneg _)
  have hintegrals := tendsto_integral_of_dominated_convergence
    (fun x ↦ |f x| * Real.exp |L x|)
    (F := partialSum)
    (fun n ↦ (Finset.range n).aestronglyMeasurable_fun_sum fun k _ ↦ hcoeff_meas k)
    hdom hpartial_bound hlim
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
      (𝓝 (∫ x, (f x : ℂ) * Complex.exp (z x) ∂μ)) := by
    simpa only [hpartial_zero] using hintegrals
  exact tendsto_nhds_unique hzero tendsto_const_nhds

/-- An integrable weight with exponential integrability and zero directional moments vanishes
almost everywhere. The characteristic functions of the positive and negative parts identify
the two weighted measures. -/
theorem ae_eq_zero_of_integral_directional_powers_eq_zero
    [CompleteSpace E] [SecondCountableTopology E] (hf : Integrable f μ)
    (hdom : ∀ L : StrongDual ℝ E, Integrable (fun x ↦ |f x| * Real.exp |L x|) μ)
    (hmom : ∀ (L : StrongDual ℝ E) (k : ℕ), (∫ x, f x * L x ^ k ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  let dpos (x : E) := ENNReal.ofReal (f x)
  let dneg (x : E) := ENNReal.ofReal (-f x)
  let μpos := μ.withDensity dpos
  let μneg := μ.withDensity dneg
  have hmpos : AEMeasurable dpos μ := hf.aemeasurable.ennreal_ofReal
  have hmneg : AEMeasurable dneg μ := hf.aemeasurable.neg.ennreal_ofReal
  letI : IsFiniteMeasure μpos := isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  letI : IsFiniteMeasure μneg := isFiniteMeasure_withDensity_ofReal hf.neg.hasFiniteIntegral
  have hpos_repr (x : E) : (dpos x).toReal = max (f x) 0 := by
    simp [dpos, ENNReal.toReal_ofReal']
  have hneg_repr (x : E) : (dneg x).toReal = max (-f x) 0 := by
    simp [dneg, ENNReal.toReal_ofReal']
  have hdiff (x : E) : (dpos x).toReal - (dneg x).toReal = f x := by
    rw [hpos_repr, hneg_repr]
    rcases le_total 0 (f x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hmeas_eq : μpos = μneg := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    let g (x : E) := Complex.exp ((L x : ℂ) * Complex.I)
    have hg : AEStronglyMeasurable g μ := by
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    have hgnorm (x : E) : ‖g x‖ = 1 := by
      simp [g, Complex.norm_exp, Complex.mul_re]
    have hi (d : E → ℝ≥0∞) (hd : AEMeasurable d μ)
        (hle : ∀ x, (d x).toReal ≤ |f x|) :
        Integrable (fun x ↦ (d x).toReal • g x) μ := by
      refine hf.norm.mono' (hd.ennreal_toReal.aestronglyMeasurable.smul hg) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, hgnorm, mul_one, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa [Real.norm_eq_abs] using hle x
    have hipos := hi dpos hmpos fun x ↦ by
      rw [hpos_repr]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hineg := hi dneg hmneg fun x ↦ by
      rw [hneg_repr]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    change (∫ x, g x ∂μ.withDensity dpos) = ∫ x, g x ∂μ.withDensity dneg
    have hltpos : ∀ᵐ x ∂μ, dpos x < ∞ := ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top
    have hltneg : ∀ᵐ x ∂μ, dneg x < ∞ := ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmpos hltpos,
      integral_withDensity_eq_integral_toReal_smul₀ hmneg hltneg]
    apply sub_eq_zero.mp
    rw [← integral_sub hipos hineg]
    simp_rw [← sub_smul, hdiff]
    exact integral_weighted_complexExp_eq_zero hf L (hdom L) (hmom L)
  have hpos : ∀ᵐ x ∂μpos, 0 < f x :=
    (ae_withDensity_iff' hmpos).2 <| ae_of_all _ fun x hx ↦
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hneg : ∀ᵐ x ∂μneg, f x < 0 :=
    (ae_withDensity_iff' hmneg).2 <| ae_of_all _ fun x hx ↦
      neg_pos.mp (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx))
  have hneg_pos : ∀ᵐ x ∂μpos, f x < 0 := by rw [hmeas_eq]; exact hneg
  have hpos_neg : ∀ᵐ x ∂μneg, 0 < f x := by rw [← hmeas_eq]; exact hpos
  have h1 := (ae_withDensity_iff' hmpos).1 hneg_pos
  have h2 := (ae_withDensity_iff' hmneg).1 hpos_neg
  filter_upwards [h1, h2] with x hx₁ hx₂
  change f x = 0
  rcases lt_trichotomy (f x) 0 with hx | hx | hx
  · exact False.elim (hx.not_gt (hx₂ (ENNReal.ofReal_pos.mpr (neg_pos.mpr hx)).ne'))
  · exact hx
  · exact False.elim (hx.not_gt (hx₁ (ENNReal.ofReal_pos.mpr hx).ne'))

end EaLejepa

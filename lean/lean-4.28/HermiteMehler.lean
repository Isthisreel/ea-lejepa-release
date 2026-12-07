import HermiteBridge
import EaLejepa.MehlerL2
import Mathlib.Probability.Moments.Variance
import EaLejepa.HermiteMulti
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mehler's correlation identity for LeJEPA PR 2

This file extends `HermiteBridge.lean` (public Gist revision
`2abe493df71d033bd73f5bd0bf2c85d4e8b69246`). It uses Lean 4.28.0, the
LeJEPA PR head `c0025e9`, and the published Hermite completeness axiom
of EaLejepa at `e0e8f4a`.

`HermiteBridge.hasSum_isotropic_mehler` proves series convergence and
identifies its sum with the population cross-moment of the two views.
`HermiteBridge.hcorr_eq_for_PR` supplies the corresponding premise of
`hermite_identifiability`.
-/

open MeasureTheory ProbabilityTheory EaLejepa
open scoped BigOperators

namespace HermiteBridge

private abbrev Coords (n : ℕ) := Fin n → ℝ

/-- The two Gaussian views are obtained from independent standard Gaussian vectors
by retaining the first vector and making one isotropic OU step with the second. -/
noncomputable def isotropicPair (n : ℕ) (ρ : ℝ) : Measure (Coords n × Coords n) :=
  Measure.map (fun p : Coords n × Coords n =>
    (p.1, ouStep (fun _ => 1) (-Real.log ρ) p.1 p.2))
    ((stdGaussian n).prod (stdGaussian n))

theorem isotropicPair_eq_map {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    isotropicPair n ρ = Measure.map (fun p : Coords n × Coords n =>
      (p.1, fun i => ρ * p.1 i + Real.sqrt (1 - ρ ^ 2) * p.2 i))
      ((stdGaussian n).prod (stdGaussian n)) := by
  have hstep (x η : Coords n) :
      ouStep (fun _ => 1) (-Real.log ρ) x η =
        fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * η i := by
    funext i
    simp [ouStep, ouCoeff, Real.exp_log hρ]
  exact congrArg (fun f : Coords n × Coords n → Coords n × Coords n =>
    Measure.map f ((stdGaussian n).prod (stdGaussian n)))
    (funext fun p => congrArg (Prod.mk p.1) (hstep p.1 p.2))

noncomputable def isoTransition {n : ℕ} (ρ : ℝ) (ψ : Coords n → ℝ) : Coords n → ℝ :=
  transitionOp (fun _ => 1) (-Real.log ρ) ψ

private theorem step_preserves {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    MeasurePreserving
      (fun p : Coords n × Coords n => ouStep (fun _ => 1) (-Real.log ρ) p.1 p.2)
      ((stdGaussian n).prod (stdGaussian n)) (stdGaussian n) :=
  ouStep_measurePreserving (fun _ => zero_le_one) (neg_nonneg.mpr (Real.log_neg hρ0 hρ1).le)

theorem isotropicPair_marginals {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    MeasurePreserving Prod.fst (isotropicPair n ρ) (stdGaussian n) ∧
      MeasurePreserving Prod.snd (isotropicPair n ρ) (stdGaussian n) := by
  have hS := step_preserves (n := n) hρ0 hρ1
  have hΦ := measurable_fst.prodMk hS.measurable
  constructor
  · refine ⟨measurable_fst, ?_⟩
    rw [isotropicPair, Measure.map_map measurable_fst hΦ]
    exact measurePreserving_fst.map_eq
  · refine ⟨measurable_snd, ?_⟩
    rw [isotropicPair, Measure.map_map measurable_snd hΦ]
    exact hS.map_eq

theorem jointMoment_eq_transition {n : ℕ} {ρ : ℝ} {ψ : Coords n → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψ : MemLp ψ 2 (stdGaussian n)) :
    (∫ p, ψ p.1 * ψ p.2 ∂isotropicPair n ρ) =
      ∫ x, ψ x * isoTransition ρ ψ x ∂stdGaussian n := by
  have hS := step_preserves (n := n) hρ0 hρ1
  have hΦ := measurable_fst.prodMk hS.measurable
  obtain ⟨hfst, hsnd⟩ := isotropicPair_marginals (n := n) hρ0 hρ1
  have hprod : Integrable (fun p : Coords n × Coords n => ψ p.1 * ψ p.2)
      (isotropicPair n ρ) :=
    (hψ.comp_measurePreserving hfst).integrable_mul (hψ.comp_measurePreserving hsnd)
  have hmix : Integrable (fun p : Coords n × Coords n =>
      ψ p.1 * ψ (ouStep (fun _ => 1) (-Real.log ρ) p.1 p.2))
      ((stdGaussian n).prod (stdGaussian n)) :=
    (hψ.comp_measurePreserving measurePreserving_fst).integrable_mul
      (hψ.comp_measurePreserving hS)
  rw [isotropicPair, integral_map hΦ.aemeasurable hprod.aestronglyMeasurable]
  rw [integral_prod _ hmix]
  simp only [isoTransition, transitionOp, condExpGivenZ, integral_const_mul]

/-- Averaging the OU update in the independent noise preserves square integrability. -/
theorem memLp_isoTransition {n : ℕ} {ρ : ℝ} {ψ : Coords n → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψ : MemLp ψ 2 (stdGaussian n)) :
    MemLp (isoTransition ρ ψ) 2 (stdGaussian n) := by
  let F : Coords n × Coords n → ℝ :=
    fun p => ψ (ouStep (fun _ => 1) (-Real.log ρ) p.1 p.2)
  have hF : MemLp F 2 ((stdGaussian n).prod (stdGaussian n)) :=
    hψ.comp_measurePreserving (step_preserves hρ0 hρ1)
  have hT : AEStronglyMeasurable (isoTransition ρ ψ) (stdGaussian n) :=
    hF.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hT).mpr
  apply hF.integrable_sq.integral_prod_left.mono' (hT.pow 2)
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF.integrable_sq.prod_right_ae]
    with x hx hx2
  have hsec : MemLp (fun y => F (x, y)) 2 (stdGaussian n) :=
    (memLp_two_iff_integrable_sq hx).mpr hx2
  have hv := variance_nonneg (fun y => F (x, y)) (stdGaussian n)
  rw [variance_eq_sub hsec] at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp hv

theorem coeff_isoTransition {n : ℕ} {ρ : ℝ} {ψ : Coords n → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψ : MemLp ψ 2 (stdGaussian n)) (α : MultiIndex n) :
    hermiteCoeff (isoTransition ρ ψ) α = ρ ^ (∑ j, α j) * hermiteCoeff ψ α := by
  have hK : PositiveRates (fun _ : Fin n => (1 : ℝ)) := fun _ => zero_lt_one
  rw [isoTransition, hermiteCoeff_transitionOp hK (neg_pos.mpr (Real.log_neg hρ0 hρ1)) hψ]
  have hr : rate (fun _ : Fin n => (1 : ℝ)) α = ((∑ i, α i : ℕ) : ℝ) := by simp [rate]
  rw [eigenvalue, hr, neg_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hρ0]

end HermiteBridge

open MeasureTheory EaLejepa
open scoped InnerProductSpace

namespace HermiteBridge

variable {n : ℕ} {f g : (Fin n → ℝ) → ℝ}

private theorem inner_toLp_eq_integral_mul
    (hf : MemLp f 2 (stdGaussian n)) (hg : MemLp g 2 (stdGaussian n)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂stdGaussian n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  first | rfl | exact mul_comm _ _

/-- Real bilinear Parseval identity for the normalized multivariate Hermite
polynomials under the standard Gaussian. -/
theorem hasSum_hermiteCoeff_mul
    (hf : MemLp f 2 (stdGaussian n)) (hg : MemLp g 2 (stdGaussian n)) :
    HasSum (fun α : MultiIndex n => hermiteCoeff f α * hermiteCoeff g α)
      (∫ x, f x * g x ∂stdGaussian n) := by
  classical
  have hm (α : MultiIndex n) : MemLp (hermiteMulti α) 2 (stdGaussian n) :=
    memLp_of_mem_polyFun (hermiteMulti_mem α) 2 (by norm_num)
  let v (α : MultiIndex n) : Lp ℝ 2 (stdGaussian n) := (hm α).toLp (hermiteMulti α)
  have hcoeff {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (stdGaussian n))
      (α : MultiIndex n) : inner ℝ (hu.toLp u) (v α) = hermiteCoeff u α :=
    inner_toLp_eq_integral_mul hu (hm α)
  have hon : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro α β
    exact (inner_toLp_eq_integral_mul (hm α) (hm β)).trans
      (integral_hermiteMulti_mul α β)
  have htotal : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro u hu
    suffices h : u = 0 by simp [h]
    apply Lp.ext
    refine (ae_eq_zero_of_hermiteCoeff_eq_zero (Lp.memLp u) ?_).trans
      (Lp.coeFn_zero ℝ 2 (stdGaussian n)).symm
    intro α
    have hv : v α ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨α, rfl⟩
    have hi : inner ℝ u (v α) = hermiteCoeff u α := by
      simpa only [Lp.toLp_coeFn] using hcoeff (Lp.memLp u) α
    exact hi.symm.trans (Submodule.inner_left_of_mem_orthogonal hv hu)
  have hright (α : MultiIndex n) : inner ℝ (v α) (hg.toLp g) = hermiteCoeff g α := by
    rw [real_inner_comm]
    exact hcoeff hg α
  have hp := (HilbertBasis.mkOfOrthogonalEqBot hon htotal).hasSum_inner_mul_inner
    (hf.toLp f) (hg.toLp g)
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot, hcoeff hf, hright,
    inner_toLp_eq_integral_mul hf hg] using hp

end HermiteBridge

open scoped BigOperators

namespace HermiteBridge

/-- Regroup a Hermite-weighted series on multi-indices by total degree. -/
theorem hasSum_group_by_degree {n : ℕ} (c : (Fin n → ℕ) → ℝ) (ρ L : ℝ)
    (h : HasSum (fun α : Fin n → ℕ => (c α) ^ 2 * ρ ^ (∑ j, α j)) L) :
    HasSum (fun d => (∑ α ∈ Finset.Nat.antidiagonalTuple n d, (c α) ^ 2) * ρ ^ d) L := by
  classical
  let D (α : Fin n → ℕ) := ∑ j, α j
  let term (α : Fin n → ℕ) := (c α) ^ 2 * ρ ^ D α
  change HasSum term L at h
  have heq (d : ℕ) : (∑' α : D ⁻¹' {d}, term α) =
      (∑ α ∈ Finset.Nat.antidiagonalTuple n d, (c α) ^ 2) * ρ ^ d := by
    have hD : D ⁻¹' {d} = (Finset.Nat.antidiagonalTuple n d : Set (Fin n → ℕ)) := by
      ext α
      exact Finset.Nat.mem_antidiagonalTuple.symm
    calc
      _ = ∑ α ∈ Finset.Nat.antidiagonalTuple n d, term α := by
        rw [hD]
        exact Finset.tsum_subtype' (Finset.Nat.antidiagonalTuple n d) term
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα => ?_
        change (c α) ^ 2 * ρ ^ (∑ j, α j) = _
        rw [Finset.Nat.mem_antidiagonalTuple.mp hα]
  simpa only [heq] using h.tsum_fiberwise D

end HermiteBridge

open MeasureTheory EaLejepa
open scoped BigOperators

namespace HermiteBridge

/-- Mehler's correlation identity for two standard Gaussian views with
coordinate correlation `ρ`. The summands are the actual degree energies of `ψ`. -/
theorem hasSum_isotropic_mehler {n : ℕ} {ρ : ℝ} {ψ : X n → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψ : MemLp ψ 2 (stdGaussian n)) :
    HasSum (fun d => energy ψ d * ρ ^ d)
      (∫ p, ψ p.1 * ψ p.2 ∂isotropicPair n ρ) := by
  rw [jointMoment_eq_transition hρ0 hρ1 hψ]
  apply hasSum_group_by_degree (hermiteCoeff ψ) ρ _
  refine (hasSum_hermiteCoeff_mul hψ (memLp_isoTransition hρ0 hρ1 hψ)).congr_fun ?_
  intro α
  rw [coeff_isoTransition hρ0 hρ1 hψ α]
  ring

/-- The `hcorr_eq` premise of `hermite_identifiability` for the corrected
encoder, using the joint law of the correlated Gaussian views. -/
theorem hcorr_eq_for_PR {n : ℕ} (enc : HermiteEncoder n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ i, (asPR enc (isotropicPair n ρ)).correlation i =
      ∑' d, ((asPR enc (isotropicPair n ρ)).spectrum i).w d * ρ ^ d := by
  intro i
  change (∫ p, component enc.toFun i p.1 * component enc.toFun i p.2 ∂isotropicPair n ρ) =
    ∑' d, (enc.spectrum i).w d * ρ ^ d
  simpa only [enc.weight_eq] using (hasSum_isotropic_mehler hρ0 hρ1 (enc.memL2 i)).tsum_eq.symm

/-- Apply the PR theorem with the spectral correlation and linearity premises discharged. -/
theorem identifiability_for_isotropicPair {n : ℕ} (enc : HermiteEncoder n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : Continuous enc.toFun)
    (hopt : alignmentLoss (asPR enc (isotropicPair n ρ)) = 2 * (1 - ρ) * ↑n)
    (hnorm : ∀ v, ‖enc.toFun v - enc.toFun 0‖ = ‖v - 0‖) :
    ∃ U : E n →ₗᵢ[ℝ] E n, ∀ z, enc.toFun z = U z :=
  hermite_identifiability (asPR enc (isotropicPair n ρ)) ρ hρ0 hρ1
    (fun i => mehler_summability (enc.spectrum i) ρ hρ0 hρ1)
    (hcorr_eq_for_PR enc hρ0 hρ1) (hlin_for_PR enc (isotropicPair n ρ) hc) hopt hnorm

end HermiteBridge

#print axioms HermiteBridge.coeff_isoTransition
#print axioms HermiteBridge.hasSum_hermiteCoeff_mul
#print axioms HermiteBridge.hasSum_isotropic_mehler
#print axioms HermiteBridge.hcorr_eq_for_PR
#print axioms HermiteBridge.identifiability_for_isotropicPair

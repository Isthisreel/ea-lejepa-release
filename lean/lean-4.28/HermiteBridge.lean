import LeJEPA.Hermite
import EaLejepa.Lemma1Proof
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory ProbabilityTheory EaLejepa
open scoped BigOperators

namespace HermiteBridge

abbrev X (n : ℕ) := Fin n → ℝ

def component {n : ℕ} (f : E n → E n) (i : Fin n) (x : X n) : ℝ :=
  f (WithLp.toLp 2 x) i

def deg {n : ℕ} (α : MultiIndex n) : ℕ := ∑ j, α j

noncomputable def energy {n : ℕ} (ψ : X n → ℝ) (d : ℕ) : ℝ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple n d, (hermiteCoeff ψ α) ^ 2

structure HermiteEncoder (n : ℕ) where
  toFun : E n → E n
  memL2 : ∀ i, MemLp (component toFun i) 2 (stdGaussian n)
  spectrum : Fin n → SpectralWeights
  weight_eq : ∀ i d, (spectrum i).w d = energy (component toFun i) d

variable {n : ℕ}

theorem coeff_eq_zero_of_energy_eq_zero {ψ : X n → ℝ}
    {α : MultiIndex n} (h : energy ψ (deg α) = 0) :
    hermiteCoeff ψ α = 0 := by
  have hmem : α ∈ Finset.Nat.antidiagonalTuple n (deg α) :=
    Finset.Nat.mem_antidiagonalTuple.mpr rfl
  have hle := Finset.single_le_sum
    (fun β (_ : β ∈ Finset.Nat.antidiagonalTuple n (deg α)) =>
      sq_nonneg (hermiteCoeff ψ β)) hmem
  change (hermiteCoeff ψ α) ^ 2 ≤ energy ψ (deg α) at hle
  rw [h] at hle
  nlinarith [sq_nonneg (hermiteCoeff ψ α)]

theorem single_of_deg_one {α : MultiIndex n} (h : deg α = 1) :
    ∃ j : Fin n, α = Pi.single j 1 := by
  classical
  change ∑ i, α i = 1 at h
  have hpos : 0 < ∑ i, α i := by omega
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => Nat.zero_le (α i))).mp hpos
  have hjle := Finset.single_le_sum (f := α)
    (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
  refine ⟨j, funext fun k => ?_⟩
  by_cases hk : k = j
  · subst k
    rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hk]
    have hle := Finset.add_le_sum (f := α) (fun i _ => Nat.zero_le (α i))
      (Finset.mem_univ k) (Finset.mem_univ j) hk
    omega

theorem scalar_ae (ψ : X n → ℝ) (hL2 : MemLp ψ 2 (stdGaussian n))
    (hs : ∀ α, hermiteCoeff ψ α ≠ 0 → ∃ j : Fin n, α = Pi.single j 1) :
    ψ =ᵐ[stdGaussian n] fun x => ∑ j, hermiteCoeff ψ (Pi.single j 1) * x j := by
  have hr := ae_eq_hermiteSum hL2
    (Finset.univ.image fun j : Fin n => (Pi.single j 1 : MultiIndex n))
    (fun α hα => by
      obtain ⟨j, rfl⟩ := hs α hα
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  filter_upwards [hr] with x hx
  rw [hx, hermiteSum, Finset.sum_image fun i _ j _ hij => single_one_injective hij]
  exact Finset.sum_congr rfl fun j _ => by rw [hermiteMulti_single_one]

noncomputable def firstMatrix (enc : HermiteEncoder n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => hermiteCoeff (component enc.toFun i) (Pi.single j 1)

noncomputable def firstMap (enc : HermiteEncoder n) : E n →ₗ[ℝ] E n :=
  Matrix.toEuclideanLin (firstMatrix enc)

theorem linear_of_degree_one_ae (enc : HermiteEncoder n)
    (hh : ∀ i d, 2 ≤ d → (enc.spectrum i).w d = 0) :
    (fun x : X n => enc.toFun (WithLp.toLp 2 x)) =ᵐ[stdGaussian n]
      (fun x => firstMap enc (WithLp.toLp 2 x)) := by
  have rows (i : Fin n) := scalar_ae (component enc.toFun i) (enc.memL2 i)
    (fun α hα => by
      apply single_of_deg_one
      by_contra hdeg
      have hz : (enc.spectrum i).w (deg α) = 0 := by
        rcases Nat.eq_zero_or_pos (deg α) with h0 | hp
        · rw [h0, (enc.spectrum i).zero_degree]
        · exact hh i _ (by omega)
      exact hα (coeff_eq_zero_of_energy_eq_zero ((enc.weight_eq i _).symm.trans hz)))
  filter_upwards [ae_all_iff.mpr rows] with x hx
  ext i
  simpa [firstMap, firstMatrix, Matrix.mulVec, dotProduct, component] using hx i

theorem full_support (n : ℕ) : (stdGaussian n).IsOpenPosMeasure := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).isOpenPosMeasure
  unfold stdGaussian
  infer_instance

theorem linear_of_degree_one (enc : HermiteEncoder n)
    (hh : ∀ i d, 2 ≤ d → (enc.spectrum i).w d = 0)
    (hc : Continuous enc.toFun) :
    ∀ z : E n, enc.toFun z = firstMap enc z := by
  letI := full_support n
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hf : Continuous (fun x : X n => enc.toFun (WithLp.toLp 2 x)) :=
    hc.comp e.continuous
  have hm : Continuous (fun x : X n => firstMap enc (WithLp.toLp 2 x)) :=
    (firstMap enc).continuous_of_finiteDimensional.comp e.continuous
  have heq := MeasureTheory.Measure.eq_of_ae_eq (linear_of_degree_one_ae enc hh) hf hm
  exact fun z => congrFun heq (WithLp.ofLp z)

/-- Correlations are taken under the supplied joint law of the two views. -/
noncomputable def asPR (enc : HermiteEncoder n) (ν : Measure (X n × X n)) :
    _root_.HermiteEncoder n where
  toFun := enc.toFun
  spectrum := enc.spectrum
  correlation i := ∫ p, component enc.toFun i p.1 * component enc.toFun i p.2 ∂ν

/-- A proof of the pointwise hypothesis as stated at the head of PR 2. -/
theorem hlin_for_PR (enc : HermiteEncoder n) (ν : Measure (X n × X n))
    (hc : Continuous enc.toFun) :
    (∀ i d, 2 ≤ d → ((asPR enc ν).spectrum i).w d = 0) →
      ∃ M : E n →ₗ[ℝ] E n, ∀ z, (asPR enc ν).toFun z = M z :=
  fun hh => ⟨firstMap enc, linear_of_degree_one enc hh hc⟩

end HermiteBridge

#print axioms HermiteBridge.linear_of_degree_one_ae
#print axioms HermiteBridge.linear_of_degree_one

#print axioms HermiteBridge.hlin_for_PR

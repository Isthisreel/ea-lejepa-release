import EaLejepa.Step3
import EaLejepa.Lemma1

/-!
# EaLejepa.Lemma1Proof — proof of Lemma 1

Assembly of steps 1, 2 and 3 (Appendix A.1 of the note):
1. (i) ⟹ the Hermite support of `ψ` lies in `E_a = {⟨α, K⟩ = κ}`, finite,
   `a = e^{−κh}` (`step1`);
2. `ψ = P := Σ_{α∈E_a} c_α H_α` a.e. (`ae_eq_hermiteSum`); (i), (ii) transfer
   to `P`; (ii) ⟹ `d_β ≠ 0, β ≠ 0 ⟹ ⟨β, K⟩ = 2κ` (`step2_rate`);
3. positivity ⟹ support ⊆ `{eᵢ : Kᵢ = κ}` (`step3`);
then `H_{eᵢ}(z) = zᵢ` gives `ψ(z) = ⟨q, z⟩` a.e. with `qᵢ = c_{eᵢ}`.

## Status

| component                         | status                                   |
|-----------------------------------|------------------------------------------|
| `H_{eᵢ}(z) = zᵢ`                  | VERIFIED                                 |
| **Lemma 1** (`EaLejepa.lemma1`)   | VERIFIED, 1 axiom (completeness)         |
-/

open MeasureTheory

namespace EaLejepa

variable {n : ℕ}

/-- `H_{eᵢ}(z) = zᵢ`. -/
theorem hermiteMulti_single_one (i : Fin n) (z : Fin n → ℝ) :
    hermiteMulti (Pi.single i 1) z = z i := by
  rw [hermiteMulti, Fintype.prod_eq_single i fun j hj => by
    rw [Pi.single_eq_of_ne hj, normHermite_zero]]
  rw [Pi.single_eq_same, normHermite_one]

theorem single_one_injective : Function.Injective (fun i : Fin n => (Pi.single i 1 : MultiIndex n)) := by
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact one_ne_zero this

/-- **Lemma 1 of the note**, proved. -/
theorem lemma1 : Lemma1Statement := by
  intro n K h ψ hψ hmean hvar hK hh a hi hii
  obtain ⟨κ, hκ, ha, hsupp, hfin⟩ := step1 hK hh hψ hmean hvar hi
  subst ha
  -- Step 2: passage to the finite sum `P`.
  have hF : ∀ α ∈ hfin.toFinset, α ∈ levelSet K κ := fun α hα => hfin.mem_toFinset.mp hα
  have hψP := ae_eq_hermiteSum hψ hfin.toFinset fun α hα => hfin.mem_toFinset.mpr (hsupp α hα)
  have hP := hermiteSum_mem_polyFun hfin.toFinset (hermiteCoeff ψ)
  have hiP := (condMeanZero_congr hK hh hψP _).mp hi
  have hiiP := (condSecondMomentConst_congr hK hh hψP _).mp hii
  have hd := fun β hβ hdβ => step2_rate hK hh hP hiP hiiP β hβ hdβ
  -- Step 3: shape of the support.
  have hshape : ∀ α, hermiteCoeff ψ α ≠ 0 → ∃ i, α = Pi.single i 1 ∧ K i = κ :=
    fun α hα => step3 hK hκ hfin.toFinset hF (hermiteCoeff ψ) hd
      (hfin.mem_toFinset.mpr (hsupp α hα)) hα
  refine ⟨κ, fun i => hermiteCoeff ψ (Pi.single i 1), ?_, ?_, ?_, rfl⟩
  · -- `C_κ` is a class (non-empty).
    obtain ⟨α, -, hα⟩ := exists_ne_zero_hermiteCoeff hψ hmean hvar
    obtain ⟨i, -, hKi⟩ := hshape α hα
    exact ⟨i, hKi⟩
  · -- `supp(q) ⊆ C_κ`.
    intro i hq
    obtain ⟨j, hij, hKj⟩ := hshape _ hq
    rw [single_one_injective hij]
    exact hKj
  · -- `ψ(z) = ⟨q, z⟩` a.e.
    have hψE := ae_eq_hermiteSum hψ (Finset.univ.image fun i => (Pi.single i 1 : MultiIndex n))
      fun α hα => by
        obtain ⟨i, rfl, -⟩ := hshape α hα
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    filter_upwards [hψE] with z hz
    rw [hz, hermiteSum, Finset.sum_image fun i _ j _ hij => single_one_injective hij]
    exact Finset.sum_congr rfl fun i _ => by rw [hermiteMulti_single_one]

end EaLejepa

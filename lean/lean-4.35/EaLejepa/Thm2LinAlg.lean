import EaLejepa.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# EaLejepa.Thm2LinAlg — linear algebra of Theorem 2 (axiom-free)

"Its own step is elementary linear algebra" (note, §4). Vectors
`q_j ∈ ℝⁿ` (`j < m`), each supported on a single class:
`q j i ≠ 0 → K i = κ j`. Gram matrix `G_{jk} = ⟨q_j, q_k⟩`.

## Status

| component                                                    | status   |
|--------------------------------------------------------------|----------|
| `det G ≠ 0` ⟹ `(q_j)` linearly independent                  | VERIFIED |
| linearly independent family ⟹ `m ≤ n`                       | VERIFIED |
| `m_c ≤ d_c` (linearly independent family in `ℝ^{C_c}`)      | VERIFIED |
| `m = n` and `m_c ≤ d_c` ⟹ bijection `π` respecting the classes | VERIFIED |
| `ΠQ` invertible                                              | VERIFIED |
| `G = 1` ⟹ orthonormality                                    | VERIFIED |
| `G = 1`, `m = n` ⟹ blocks in `O(d_c)`                        | VERIFIED |
| `G = 1`, `m = n`, `K` injective ⟹ `q_{π i} = ±eᵢ`            | VERIFIED |
-/

open Matrix

namespace EaLejepa

variable {n m : ℕ}

/-- Gram matrix `G_{jk} = ⟨q_j, q_k⟩`. -/
def gram (q : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => ∑ i, q j i * q k i

/-- (H3) ⟹ linear independence: `det G ≠ 0 ⟹ (q_j)` linearly independent. -/
theorem linearIndependent_of_gram_det_ne_zero {q : Fin m → Fin n → ℝ}
    (h : (gram q).det ≠ 0) : LinearIndependent ℝ q := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : g ᵥ* gram q = 0 := by
    funext k
    have hcoord : ∀ i, ∑ j, g j * q j i = 0 := fun i => by
      have := congrFun hg i
      simpa [Finset.sum_apply] using this
    simp only [vecMul, dotProduct, gram, of_apply, Pi.zero_apply]
    calc ∑ j, g j * ∑ i, q j i * q k i = ∑ i, (∑ j, g j * q j i) * q k i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hcoord]
  intro j
  exact congrFun (eq_zero_of_vecMul_eq_zero h hvec) j

/-- `m ≤ n` for a linearly independent family in `ℝⁿ`. -/
theorem card_le_of_linearIndependent {q : Fin m → Fin n → ℝ} (hli : LinearIndependent ℝ q) :
    m ≤ n := by
  have := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- `m_c ≤ d_c`: the `q_j` of class `c` form a linearly independent family in `ℝ^{C_c}`. -/
theorem card_class_le {K : Fin n → ℝ} {κ : Fin m → ℝ} {q : Fin m → Fin n → ℝ}
    (hsupp : ∀ j i, q j i ≠ 0 → K i = κ j) (hli : LinearIndependent ℝ q) (c : ℝ) :
    Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c} := by
  classical
  let R : (Fin n → ℝ) →ₗ[ℝ] ({i // K i = c} → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hli' : LinearIndependent ℝ (fun j : {j // κ j = c} => R (q j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- `Σ g_j q_j` vanishes on `C_c` (hypothesis) and outside `C_c` (support).
    have hzero : ∑ j : {j // κ j = c}, g j • q j = 0 := by
      funext i
      by_cases hi : K i = c
      · have := congrFun hg ⟨i, hi⟩
        simpa [R, LinearMap.funLeft, Finset.sum_apply] using this
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : q j i = 0 := by
          by_contra hq
          exact hi ((hsupp j i hq).trans j.2)
        rw [this, mul_zero]
    have hsub := hli.comp (Subtype.val : {j // κ j = c} → Fin m) Subtype.val_injective
    exact (Fintype.linearIndependent_iff.mp hsub) g hzero
  have := hli'.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  simpa [Nat.card_eq_fintype_card] using this

/-- Saturation: if `m = n` and `m_c ≤ d_c` for every `c`, there is a bijection
`π` from the latent coordinates to the outputs that respects the classes. -/
theorem exists_classEquiv {K : Fin n → ℝ} {κ : Fin m → ℝ} (hmn : m = n)
    (hle : ∀ c, Nat.card {j // κ j = c} ≤ Nat.card {i // K i = c}) :
    ∃ π : Fin n ≃ Fin m, ∀ i, κ (π i) = K i := by
  classical
  -- Equality of the cardinalities of all the fibers.
  set S : Finset ℝ := Finset.univ.image K ∪ Finset.univ.image κ with hS
  have hn : ∑ c ∈ S, (Finset.univ.filter (fun i => K i = c)).card = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_union_left _
      (Finset.mem_image_of_mem K (Finset.mem_univ i)))]
    simp
  have hm : ∑ c ∈ S, (Finset.univ.filter (fun j => κ j = c)).card = m := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_union_right _
      (Finset.mem_image_of_mem κ (Finset.mem_univ j)))]
    simp
  have hle' : ∀ c ∈ S, (Finset.univ.filter (fun j => κ j = c)).card ≤
      (Finset.univ.filter (fun i => K i = c)).card := by
    intro c _
    have := hle c
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using this
  have heqS := (Finset.sum_eq_sum_iff_of_le hle').mp (by rw [hm, hn, hmn])
  have hcard : ∀ c, Fintype.card {i // K i = c} = Fintype.card {j // κ j = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hc : c ∈ S
    · exact (heqS c hc).symm
    · have h1 : Finset.univ.filter (fun i => K i = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hc (Finset.mem_union_left _ (hi ▸ Finset.mem_image_of_mem K (Finset.mem_univ i)))
      have h2 : Finset.univ.filter (fun j => κ j = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hj
        exact hc (Finset.mem_union_right _ (hj ▸ Finset.mem_image_of_mem κ (Finset.mem_univ j)))
      rw [h1, h2, Finset.card_empty, Finset.card_empty]
  refine ⟨Equiv.ofFiberEquiv (f := K) (g := κ) fun c => Fintype.equivOfCardEq (hcard c), ?_⟩
  intro i
  exact Equiv.ofFiberEquiv_map _ i

/-- `Q` (rows `q_{π i}`) is invertible when `(q_j)` is linearly independent and `π` bijective. -/
theorem isUnit_of_linearIndependent {q : Fin m → Fin n → ℝ} (hli : LinearIndependent ℝ q)
    (π : Fin n ≃ Fin m) : IsUnit (Matrix.of fun i i' => q (π i) i') := by
  rw [← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp π π.injective

/-- (H3′): `G = 1` ⟹ the `q_j` are orthonormal. -/
theorem orthonormal_of_gram_eq_one {q : Fin m → Fin n → ℝ} (h : gram q = 1) (j k : Fin m) :
    ∑ i, q j i * q k i = if j = k then 1 else 0 := by
  have := congrFun (congrFun h j) k
  simpa [gram, Matrix.one_apply] using this

/-- (H3′), `m = n`: every diagonal block of `ΠQ` is orthogonal. -/
theorem block_mem_orthogonalGroup {K : Fin n → ℝ} {κ : Fin m → ℝ} {q : Fin m → Fin n → ℝ}
    (hsupp : ∀ j i, q j i ≠ 0 → K i = κ j) (h : gram q = 1) (π : Fin n ≃ Fin m)
    (hπ : ∀ i, κ (π i) = K i) (c : ℝ) :
    (Matrix.of fun (i i' : {i // K i = c}) => q (π i) i') ∈
      Matrix.orthogonalGroup {i // K i = c} ℝ := by
  classical
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i i''
  simp only [mul_apply, transpose_apply, of_apply, one_apply]
  -- The sum over `C_c` is the full sum: outside `C_c`, `q (π i)` vanishes.
  have hfull : ∑ i' : {i // K i = c}, q (π i) i' * q (π i'') i' =
      ∑ i', q (π i) i' * q (π i'') i' := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i' => K i' = c) (by simp)
      (fun i' => q (π i) i' * q (π i'') i')]
    refine Finset.sum_filter_of_ne fun i' _ hne => ?_
    by_contra hK
    apply hne
    have : q (π i) i' = 0 := by
      by_contra hq
      exact hK ((hsupp _ i' hq).trans ((hπ i).trans i.2))
    rw [this, zero_mul]
  rw [hfull, orthonormal_of_gram_eq_one h]
  by_cases hii : i = i''
  · simp [hii]
  · rw [if_neg (fun h => hii (Subtype.ext (π.injective h))), if_neg hii]

/-- (H3′), `m = n`, `K` injective: `q_{π i} = s_i e_i` with `s_i = ±1`. -/
theorem single_sign_of_injective {K : Fin n → ℝ} {κ : Fin m → ℝ} {q : Fin m → Fin n → ℝ}
    (hsupp : ∀ j i, q j i ≠ 0 → K i = κ j) (h : gram q = 1) (π : Fin n ≃ Fin m)
    (hπ : ∀ i, κ (π i) = K i) (hK : Function.Injective K) (i : Fin n) :
    (∀ i', i' ≠ i → q (π i) i' = 0) ∧ (q (π i) i = 1 ∨ q (π i) i = -1) := by
  have hoff : ∀ i', i' ≠ i → q (π i) i' = 0 := by
    intro i' hi'
    by_contra hq
    exact hi' (hK ((hsupp _ i' hq).trans (hπ i)))
  refine ⟨hoff, ?_⟩
  have hnorm := orthonormal_of_gram_eq_one h (π i) (π i)
  rw [if_pos rfl, Fintype.sum_eq_single i fun i' hi' => by rw [hoff i' hi', zero_mul]] at hnorm
  exact mul_self_eq_one_iff.mp hnorm

end EaLejepa

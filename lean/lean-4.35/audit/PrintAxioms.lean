import EaLejepa

/-! Axioms of Hermite completeness, Lemma 1, Theorem 2, and their controls.
Run: `lake env lean audit/PrintAxioms.lean`. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms EaLejepa.ae_eq_zero_of_hermiteCoeff_eq_zero
#print axioms EaLejepa.levelSet_finite
#print axioms EaLejepa.step1_coeff
#print axioms EaLejepa.step1_coeff_eigenSupport
#print axioms EaLejepa.ouStep_measurePreserving
#print axioms EaLejepa.condMeanZero_iff_transitionOp
#print axioms EaLejepa.step1
#print axioms EaLejepa.step1_eigenSupport

-- Milestone 2
#print axioms EaLejepa.integral_normHermite_mul
#print axioms EaLejepa.integral_hermiteMulti_mul
#print axioms EaLejepa.step2
#print axioms EaLejepa.step3
#print axioms EaLejepa.lemma1
#print axioms EaLejepa.transitionOp_hermiteMulti
#print axioms EaLejepa.counterexample_he2
#print axioms EaLejepa.counterexample_mix
#print axioms EaLejepa.lemma1_converse
#print axioms EaLejepa.lemma1_hypotheses_satisfiable
#print axioms EaLejepa.condExp_comap_fst_ae_eq
#print axioms EaLejepa.condMeanZeroCE_iff
#print axioms EaLejepa.condSecondMomentConstCE_iff
#print axioms EaLejepa.lemma1_condExp
#print axioms EaLejepa.hermiteCoeff_transitionOp_hermiteSum
#print axioms EaLejepa.lemma1_nonvacuous
#print axioms EaLejepa.lemma1_hypothesis_ii_needed
#print axioms EaLejepa.lemma1_hypothesis_i_needed

-- Milestone 3: Mehler on L² proved (former axiom), reversibility of the OU transition
#print axioms EaLejepa.hermiteCoeff_transitionOp
#print axioms EaLejepa.ouPair_measurePreserving

-- Milestone 3: Theorem 2
#print axioms EaLejepa.linearIndependent_of_gram_det_ne_zero
#print axioms EaLejepa.exists_classEquiv
#print axioms EaLejepa.block_mem_orthogonalGroup
#print axioms EaLejepa.output_linear
#print axioms EaLejepa.covMatrix_eq_gram
#print axioms EaLejepa.theorem2
#print axioms EaLejepa.theorem2_whitened
#print axioms EaLejepa.theorem2_conclusion1_needs_H3
#print axioms EaLejepa.theorem2_H3_needed
#print axioms EaLejepa.theorem2_PiS_needs_whitening
#print axioms EaLejepa.theorem2_hypotheses_satisfiable

-- Appendix A.2 (1) as corrected: per-output variants (Var(ψ_j) > 0 instead of (H3))
#print axioms EaLejepa.not_ae_const_of_var_pos
#print axioms EaLejepa.var_pos_of_det_ne_zero
#print axioms EaLejepa.integral_eq_zero_of_condMeanZero_of_not_const
#print axioms EaLejepa.output_linear_of_not_const
#print axioms EaLejepa.output_linear_of_var_pos

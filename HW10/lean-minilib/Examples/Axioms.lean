/-
# Examples.Axioms

招牌定理的 `#print axioms` 輸出（人工檢視用）。全部定理的自動稽核見 `scripts/AxiomAudit.lean`。
-/

import Minilib

/-! ## 11. 公理稽核

編譯時的 `#print axioms` 輸出可確認每個結果依賴哪些公理。
-/

#print axioms Minilib.em
#print axioms Minilib.Ring.mul_zero
#print axioms Minilib.LinearOrderedField.sq_nonneg
#print axioms Minilib.Real.sqrt2_exists
#print axioms Minilib.Complex.normSq_mul
#print axioms Minilib.Poly.eval_eq_divLin
#print axioms Minilib.LinearOrderedField.abs_triangle
#print axioms Minilib.LinearOrderedField.lim_add
#print axioms Minilib.LinearOrderedField.abs_mul
#print axioms Minilib.LinearOrderedField.lim_mul
#print axioms Minilib.LinearOrderedField.lim_unique
#print axioms Minilib.LinearOrderedField.deriv_id
#print axioms Minilib.LinearOrderedField.deriv_add
#print axioms Minilib.LinearOrderedField.deriv_continuous
#print axioms Minilib.LinearOrderedField.deriv_mul
#print axioms Minilib.LinearOrderedField.deriv_comp
#print axioms Minilib.LinearOrderedField.continuousAt_comp
#print axioms Minilib.LinearOrderedField.continuousAt_of_deriv
#print axioms Minilib.RealAnalysis.continuousOn_bddAbove
#print axioms Minilib.RealAnalysis.EVT
#print axioms Minilib.RealAnalysis.EVT_min
#print axioms Minilib.RealAnalysis.IVT
#print axioms Minilib.LinearOrderedField.fermat
#print axioms Minilib.RealAnalysis.rolle
#print axioms Minilib.RealAnalysis.MVT
#print axioms Minilib.ProbSpace.p_compl
#print axioms Minilib.Stats.binom_mean
#print axioms Minilib.Stats.binom_var
#print axioms Minilib.Stats.weak_lln_tendsTo
#print axioms Minilib.Real.sqrt_add_le
#print axioms Minilib.RealAnalysis.odd_degree_root
#print axioms Minilib.Poly.card_roots_le
#print axioms Minilib.Real.quadratic_formula
#print axioms Minilib.RealAnalysis.monotone_convergence
#print axioms Minilib.RealAnalysis.continuousAt_iff_seq
#print axioms Minilib.Point.tangent_perp_radius
#print axioms Minilib.Point.schwarz
#print axioms Minilib.Point.fderiv_comp_curve
#print axioms Minilib.Point.fderiv_of_continuous_partials
#print axioms Minilib.Complex.quadratic_has_root
#print axioms Minilib.RealAnalysis.heine_cantor
#print axioms Minilib.Series.exp_summable
#print axioms Minilib.Exp.deriv_exp
#print axioms Minilib.Exp.exp_add
#print axioms Minilib.Exp.ode_solution
#print axioms Minilib.Log.log_mul
#print axioms Minilib.Log.deriv_log
#print axioms Minilib.Trig.sin_sq_add_cos_sq
#print axioms Minilib.Trig.sin_add_cos_add
#print axioms Minilib.Integral.rsum_close
#print axioms Minilib.Integral.integral_add_interval
#print axioms Minilib.FTC.ftc1
#print axioms Minilib.FTC.ftc2
#print axioms Minilib.FTC.integral_by_parts
#print axioms Minilib.Topology.continuous_iff_isOpen_preimage
#print axioms Minilib.Topology.exists_max
#print axioms Minilib.Series.ratio_test_abs
#print axioms Minilib.RealAnalysis.monotone_of_deriv_nonneg
#print axioms Minilib.NumberTheory.no_sqrt_two
#print axioms Minilib.Fn.cantor
#print axioms Minilib.NumberTheory.exists_prime_gt
#print axioms Minilib.LinearOrderedField.deriv_div
#print axioms Minilib.Complex.conj_root
#print axioms Minilib.Binomial.binomial
#print axioms Minilib.Point.law_of_cosines
#print axioms Minilib.RealAnalysis.lhopital
#print axioms Minilib.Matrix.mul_assoc
#print axioms Minilib.Matrix.det2_mul
#print axioms Minilib.Matrix.det3_mul
#print axioms Minilib.Matrix.det_mul
#print axioms Minilib.Matrix.det_transpose
#print axioms Minilib.Matrix.cayley_hamilton
#print axioms Minilib.Complex.euler_identity
#print axioms Minilib.Complex.fta
#print axioms Minilib.Matrix.det_update_row
#print axioms Minilib.Matrix.det_lower_triangular
#print axioms Minilib.Matrix.det_upper_triangular
#print axioms Minilib.Matrix.cramer2
#print axioms Minilib.Point.circumcenter_exists
#print axioms Minilib.Point.apollonius
#print axioms Minilib.NumberTheory.fermat_little
#print axioms Minilib.NumberTheory.wilson
#print axioms Minilib.NumberTheory.euler
#print axioms Minilib.RealAnalysis.cauchy_iff
#print axioms Minilib.Series.harmonic_diverges
#print axioms Minilib.GroupHom.injective_iff_ker
#print axioms Minilib.FiniteGroup.lagrange
#print axioms Minilib.RingHom.ker_isIdeal
#print axioms Minilib.RingHom.field_hom_injective
#print axioms Minilib.LinearOrderedField.deriv_inverse
#print axioms Minilib.RealAnalysis.convex_of_deriv2_nonneg
#print axioms Minilib.NumberTheory.prime_factorization_unique
#print axioms Minilib.RealAnalysis.taylor2
#print axioms Minilib.SetTheory.lfp_fixed
#print axioms Minilib.SetTheory.schroeder_bernstein
#print axioms Minilib.SetTheory.pair_bijective
#print axioms Minilib.SetTheory.countable_iUnion
#print axioms Minilib.Fin.le_of_injective
#print axioms Minilib.pigeonhole
#print axioms Minilib.Contraction.contraction_fixed
#print axioms Minilib.Series.cauchy_schwarz_sum
#print axioms Minilib.Real.sqrt_two_irrational

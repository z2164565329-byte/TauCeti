import TauCeti.NumberTheory.Maynard.OneChange

open TauCeti.SieveMaynard

-- All three comparisons concern suprema over real coefficients.
example :
    maynardPolynomialSup 104 11 < 4 ∧
    4 < maynardPolynomialSup 105 11 ∧
    maynardPolynomialSup 105 10 < 4 :=
  maynard_polynomial_threshold

-- Every vector on the original 42 terms fails to reach four. One substitution,
-- followed by a new choice of all coefficients, suffices.
example :
    (maynardMonomials 11).card = 42 ∧ maynardSwap.card = 42 ∧
    maynardMonomials 11 \ maynardSwap = {(0, 0)} ∧
    maynardSwap \ maynardMonomials 11 = {(6, 4)} ∧
    (∀ a : ℕ × ℕ → ℝ, maynardRatio 104 (realMaynardPolynomial 104 11 a) < 4) ∧
    IsMaynardAdmissible 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) ∧
    4 < maynardRatio 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) :=
  maynard_single_replacement

-- The unrestricted conclusion goes the other way in dimension 104.
example : maynardPolynomialSup 104 11 < 4 ∧ 4 < maynardM 104 :=
  ⟨maynard_polynomial_threshold.1, lt_trans (by norm_num) maynardM_104_gt⟩

#print axioms GramCertificate.bound
#print axioms maynardI_realMaynardPolynomial
#print axioms sum_maynardJ_realMaynardPolynomial
#print axioms maynardPolynomial_enclosure
#print axioms polynomialSup_104_11
#print axioms polynomialSup_105_11
#print axioms polynomialSup_105_10
#print axioms polynomialSup_interval_widths
#print axioms maynard_polynomial_threshold
#print axioms maynardRatio_104_lt_four
#print axioms maynardM_105_precise
#print axioms maynardSwap_support
#print axioms maynardSwap_ratio
#print axioms maynard_single_replacement
#print axioms maynardM_104_gt

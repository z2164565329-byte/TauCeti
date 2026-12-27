/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.FiniteBound
public import TauCeti.NumberTheory.Maynard.K104
public import TauCeti.NumberTheory.Maynard.K105
public import TauCeti.NumberTheory.Maynard.D10

/-!
# The two thresholds in Maynard's 42-term calculation

For the weighted-degree eleven family from equation (8.15) in Maynard's
paper, the best ratio is below four in dimension 104 and above four in
dimension 105. Lowering the weighted degree to ten also puts dimension 105
below four. Each optimum lies in an interval of width 10⁻⁵⁰.

These are bounds for this particular polynomial family. The two upper
bounds below four do not apply to the unrestricted variational problem.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Section 8, equation (8.15).
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

/-- Enclosure of the optimal ratio at dimension 104 and weighted degree 11. -/
theorem polynomialSup_104_11 :
    (k104d11Lower : ℝ) < maynardPolynomialSup 104 11 ∧
    maynardPolynomialSup 104 11 ≤ (k104d11Upper : ℝ) ∧
    (k104d11Lower : ℝ) < maynardM 104 := by
  exact maynardPolynomial_enclosure (by decide) (fun h ↦ quadraticMomentCoeff_104 h)
    (fun h ↦ quadraticMomentCoeff_103 h) (by decide +kernel) (by decide +kernel)
    k104d11Pos k104d11Gt k104d11Certificate

/-- Enclosure of the optimal ratio at dimension 105 and weighted degree 11. -/
theorem polynomialSup_105_11 :
    (k105d11Lower : ℝ) < maynardPolynomialSup 105 11 ∧
    maynardPolynomialSup 105 11 ≤ (k105d11Upper : ℝ) ∧
    (k105d11Lower : ℝ) < maynardM 105 := by
  exact maynardPolynomial_enclosure (by decide) (fun h ↦ quadraticMomentCoeff_105 h)
    (fun h ↦ quadraticMomentCoeff_104 h) (by decide +kernel) (by decide +kernel)
    k105d11Pos k105d11Gt k105d11Certificate

/-- Enclosure of the optimal ratio at dimension 105 and weighted degree 10. -/
theorem polynomialSup_105_10 :
    (k105d10Lower : ℝ) < maynardPolynomialSup 105 10 ∧
    maynardPolynomialSup 105 10 ≤ (k105d10Upper : ℝ) ∧
    (k105d10Lower : ℝ) < maynardM 105 := by
  exact maynardPolynomial_enclosure (by decide) (fun h ↦ quadraticMomentCoeff_105 h)
    (fun h ↦ quadraticMomentCoeff_104 h) (by decide +kernel) (by decide +kernel)
    k105d10Pos k105d10Gt k105d10Certificate

/-- All three enclosing intervals have the stated exact width. -/
theorem polynomialSup_interval_widths :
    k104d11Upper - k104d11Lower = 1 / 10 ^ 50 ∧
    k105d11Upper - k105d11Lower = 1 / 10 ^ 50 ∧
    k105d10Upper - k105d10Lower = 1 / 10 ^ 50 := by
  decide +kernel

/-- The threshold for the family used in equation (8.15), compared in two directions. -/
theorem maynard_polynomial_threshold :
    maynardPolynomialSup 104 11 < 4 ∧ 4 < maynardPolynomialSup 105 11 ∧
    maynardPolynomialSup 105 10 < 4 := by
  have h₁ : (k104d11Upper : ℝ) < 4 := by
    exact_mod_cast (by decide +kernel : k104d11Upper < 4)
  have h₂ : 4 < (k105d11Lower : ℝ) := by
    exact_mod_cast (by decide +kernel : 4 < k105d11Lower)
  have h₃ : (k105d10Upper : ℝ) < 4 := by
    exact_mod_cast (by decide +kernel : k105d10Upper < 4)
  exact ⟨polynomialSup_104_11.2.1.trans_lt h₁, h₂.trans polynomialSup_105_11.1,
    polynomialSup_105_10.2.1.trans_lt h₃⟩

/-- Even allowing every real coefficient vector in the 42-term family cannot reach four
in dimension 104. -/
theorem maynardRatio_104_lt_four (a : ℕ × ℕ → ℝ) :
    maynardRatio 104 (realMaynardPolynomial 104 11 a) < 4 := by
  have h : 0 ≤ maynardI 104 (realMaynardPolynomial 104 11 a) :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rcases h.eq_or_lt with he | hp
  · simp [maynardRatio, ← he]
  exact (maynardRatio_le_polynomialSup a hp).trans_lt maynard_polynomial_threshold.1

/-- A stronger lower bound for the unrestricted variational problem in dimension 105. -/
theorem maynardM_105_precise :
    (400206976193804713686805879340335542151374432794973 : ℝ) / 10 ^ 50 < maynardM 105 := by
  have h := polynomialSup_105_11.2.2
  unfold k105d11Lower at h
  push_cast at h
  exact h

end TauCeti.SieveMaynard

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Certificate
public import TauCeti.NumberTheory.Maynard.Fiber

/-!
# Real coefficients in Maynard's polynomial family

Fix a weighted degree D. The supremum here runs over all real choices of
the coefficients of (1-P₁)^b P₂^c with b+2c ≤ D and positive squared norm.
This finite-dimensional optimization is distinct from taking the supremum
over all admissible test functions.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Section 8, equations (8.11)–(8.15).
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Finset

/-- Maynard's polynomial of weighted degree at most D, allowing arbitrary real coefficients. -/
def realMaynardPolynomial (k D : ℕ) (a : ℕ × ℕ → ℝ) : (Fin k → ℝ) → ℝ :=
  (coordinateSimplex (Fin k)).indicator fun t ↦
    ∑ u ∈ maynardMonomials D, a u * maynardMonomial k u t

/-- All ratios attained on the specified basis, excluding zero squared norm. -/
def maynardPolynomialRatios (k D : ℕ) : Set ℝ :=
  {r | ∃ a : ℕ × ℕ → ℝ, 0 < maynardI k (realMaynardPolynomial k D a) ∧
    r = maynardRatio k (realMaynardPolynomial k D a)}

/-- Optimal ratio for the restricted family of polynomials, with no sign restriction. -/
def maynardPolynomialSup (k D : ℕ) : ℝ := sSup (maynardPolynomialRatios k D)

variable {k : ℕ}

/-- For real coefficients the first matrix still gives the squared norm. -/
theorem maynardI_realMaynardPolynomial (k D : ℕ) (a : ℕ × ℕ → ℝ) :
    maynardI k (realMaynardPolynomial k D a) =
      realGram (maynardMonomials D) (maynardGramI k) a := by
  rw [realMaynardPolynomial, maynardI_indicator]
  simp_rw [sq]
  rw [integral_coordinateSimplex_sum_mul_sum _ _ _ _ continuous_maynardMonomial
    continuous_maynardMonomial]
  simp only [integral_maynardMonomial_mul, realGram]

private theorem maynardJ_realMaynardPolynomial (m : Fin (k + 1)) (D : ℕ) (a : ℕ × ℕ → ℝ) :
    maynardJ (k + 1) m (realMaynardPolynomial (k + 1) D a) =
      ∫ t in coordinateSimplex (Fin k),
        (∑ u ∈ maynardMonomials D, a u * maynardFiber k u t) ^ 2 := by
  rw [realMaynardPolynomial, maynardJ_indicator]
  refine setIntegral_congr_fun (isClosed_coordinateSimplex _).measurableSet fun t ht ↦ ?_
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_maynardMonomial_insertNth m _ ht]
  · intro u _
    apply Continuous.intervalIntegrable
    have hi : Continuous (fun s : ℝ ↦ (m.insertNth s t : Fin (k + 1) → ℝ)) := by fun_prop
    exact continuous_const.mul ((continuous_maynardMonomial u).comp hi)

/-- For real coefficients the second matrix still gives the sum of the fibre integrals. -/
theorem sum_maynardJ_realMaynardPolynomial (k D : ℕ) (a : ℕ × ℕ → ℝ) :
    ∑ m, maynardJ k m (realMaynardPolynomial k D a) =
      realGram (maynardMonomials D) (maynardGramJ k) a := by
  cases k with
  | zero => simp [realGram, maynardGramJ, maynardGramJWith]
  | succ k =>
    simp_rw [maynardJ_realMaynardPolynomial, sq]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_coordinateSimplex_sum_mul_sum _ _ _ _ continuous_maynardFiber
        continuous_maynardFiber]
    simp only [realGram, mul_sum]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm, integral_maynardFiber_mul]

/-- Evaluating on rational coefficients agrees with the finite rational computation. -/
theorem realGram_cast (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℕ × ℕ → ℚ) (a : ℕ × ℕ → ℚ) :
    realGram S A (fun u ↦ (a u : ℝ)) = (gramForm A S a : ℝ) := by
  simp [realGram, gramForm]

end TauCeti.SieveMaynard

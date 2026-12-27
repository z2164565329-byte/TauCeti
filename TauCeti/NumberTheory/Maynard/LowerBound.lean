/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Fiber
public import TauCeti.NumberTheory.Maynard.Variational
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.NumberTheory.Maynard.Five
import TauCeti.NumberTheory.Maynard.Witness

/-!
# Maynard's lower bounds in dimensions 5 and 105

The two rational Gram evaluations give bounds for the supremum over
square-integrable test functions. The second comparison uses an explicit
integer vector. No eigenvalue approximation occurs in the proof.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Proposition 4.3 (1)–(2), equations (8.15)–(8.17).
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Set

variable {k : ℕ} {S : Finset (ℕ × ℕ)} {a : ℕ × ℕ → ℚ}

/-- Nonzero Gram forms suffice for admissibility, since the coordinate integrals agree. -/
theorem isMaynardAdmissible_maynardPolynomial
    (hI : gramForm (maynardGramI k) S a ≠ 0) (hJ : gramForm (maynardGramJ k) S a ≠ 0) :
    IsMaynardAdmissible k (maynardPolynomial k S a) := by
  have hi : maynardI k (maynardPolynomial k S a) ≠ 0 := by
    rw [maynardI_maynardPolynomial]
    exact_mod_cast hI
  refine ⟨fun _ ht ↦ indicator_of_notMem ht _, ?_, hi, ?_⟩
  · have hm : Measurable (maynardPolynomial k S a) := by
      apply Measurable.indicator _ (isClosed_coordinateSimplex _).measurableSet
      unfold maynardMonomial
      fun_prop
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    by_contra h
    exact hi (integral_undef h)
  · intro m hm
    have he (i : Fin k) : maynardJ k i (maynardPolynomial k S a) = 0 := by
      cases k with
      | zero => exact Fin.elim0 i
      | succ k =>
        rw [maynardJ_maynardPolynomial] at hm ⊢
        exact hm
    have hs := sum_maynardJ_maynardPolynomial k S a
    simp only [he, Finset.sum_const_zero] at hs
    exact hJ (by exact_mod_cast hs.symm)

/-- Convert a rational Gram quotient directly into a lower bound on the variational problem. -/
theorem maynardGram_ratio_le_maynardM
    (hI : gramForm (maynardGramI k) S a ≠ 0) (hJ : gramForm (maynardGramJ k) S a ≠ 0) :
    ((gramForm (maynardGramJ k) S a / gramForm (maynardGramI k) S a : ℚ) : ℝ) ≤
      maynardM k := by
  have h := (isMaynardAdmissible_maynardPolynomial hI hJ).ratio_le_maynardM
  rw [Rat.cast_div, ← sum_maynardJ_maynardPolynomial, ← maynardI_maynardPolynomial]
  exact h

/-- Maynard's Proposition 4.3 (1), with the exact quotient of his five-variable polynomial. -/
theorem maynardM_five_ge : (1417255 / 708216 : ℝ) ≤ maynardM 5 := by
  have hI : gramForm (maynardGramI 5) (maynardMonomials 3) maynardCoeffsFive ≠ 0 := by
    rw [gramForm_maynardGramI_five]
    norm_num
  have hJ : gramForm (maynardGramJ 5) (maynardMonomials 3) maynardCoeffsFive ≠ 0 := by
    rw [gramForm_maynardGramJ_five]
    norm_num
  have h := maynardGram_ratio_le_maynardM hI hJ
  rw [maynardGram_ratio_five] at h
  push_cast at h
  exact h

/-- The strict threshold in dimension five. -/
theorem two_lt_maynardM_five : 2 < maynardM 5 :=
  lt_of_lt_of_le (by norm_num) maynardM_five_ge

/-- A strict lower bound of `4.00206974` for the 105-dimensional supremum. -/
theorem maynardM_105_gt : (400206974 / 100000000 : ℝ) < maynardM 105 := by
  have hi := gramForm_maynardGramI_105_pos
  have h := gramForm_maynardGramJ_105_gt
  have hj := lt_trans (mul_pos (by norm_num : (0 : ℚ) < 400206974 / 100000000) hi) h
  refine lt_of_lt_of_le ?_ (maynardGram_ratio_le_maynardM hi.ne' hj.ne')
  rw [show (400206974 / 100000000 : ℝ) = ((400206974 / 100000000 : ℚ) : ℝ) by norm_num]
  exact Rat.cast_lt.mpr ((lt_div_iff₀ hi).2 h)

/-- Maynard's Proposition 4.3 (2), the threshold used for gaps at most 600. -/
theorem four_lt_maynardM_105 : 4 < maynardM 105 :=
  lt_of_lt_of_le (by norm_num) maynardM_105_gt.le

end TauCeti.SieveMaynard

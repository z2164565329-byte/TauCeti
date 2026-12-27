import TauCeti.NumberTheory.Maynard.Simplex
import TauCeti.NumberTheory.Maynard.LowerBound
import TauCeti.NumberTheory.Maynard.Power
import TauCeti.NumberTheory.Maynard.Witness
import TauCeti.NumberTheory.Maynard.Five
import Mathlib.Tactic.NormNum

open TauCeti TauCeti.SieveMaynard MeasureTheory

example : maynardG 0 2 5 = 1 := by simp

theorem maynard_degree_zero_test :
    (∫ t in coordinateSimplex (Fin 5), (1 - ∑ i, t i) ^ 2 * (∑ i, t i ^ 2) ^ (0 : ℕ)) =
      (1 : ℝ) / 2520 := by
  rw [integral_coordinateSimplex_powerSum 5 2 2 0, maynardG_zero]
  norm_num [Nat.factorial]

example :
    (∫ t in coordinateSimplex (Fin 5), (1 - ∑ i, t i) ^ 2) = (1 : ℝ) / 2520 := by
  rw [integral_coordinateSimplex_one_sub_sum_pow]
  norm_num [Nat.factorial]

example :
    (∫ t in coordinateSimplex (Fin 1), (1 - ∑ i, t i) ^ 0 * (∑ i, t i ^ 1) ^ 1) =
      (1 : ℝ) / 2 := by
  rw [integral_coordinateSimplex_powerSum 1 0 1 1]
  have h : maynardG 1 1 1 = 1 := by decide +kernel
  rw [h]
  norm_num [Nat.factorial]

#print axioms maynard_degree_zero_test

example : (1417255 / 708216 : ℝ) ≤ maynardM 5 ∧ (2 : ℝ) < maynardM 5 :=
  ⟨maynardM_five_ge, two_lt_maynardM_five⟩

example : (400206974 / 100000000 : ℝ) < maynardM 105 ∧ (4 : ℝ) < maynardM 105 :=
  ⟨maynardM_105_gt, four_lt_maynardM_105⟩

#print axioms maynardG_eq_correction_add
#print axioms integral_coordinateSimplex_powerSum
#print axioms maynardRatio_power_lt_four
#print axioms tendsto_maynardRatio_power
#print axioms gramForm_maynardGramI_105_pos
#print axioms gramForm_maynardGramJ_105_gt
#print axioms maynardI_maynardPolynomial
#print axioms sum_maynardJ_maynardPolynomial
#print axioms isMaynardAdmissible_maynardPolynomial
#print axioms maynardM_five_ge
#print axioms two_lt_maynardM_five
#print axioms maynardM_105_gt
#print axioms four_lt_maynardM_105

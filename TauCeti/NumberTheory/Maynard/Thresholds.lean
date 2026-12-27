/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.LowerBound
public import TauCeti.NumberTheory.Maynard.Weighted
import TauCeti.NumberTheory.Maynard.Power
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dimension thresholds in the simplex variational problem

The logarithmic bound and three trial functions characterize all dimensions
where the supremum exceeds two. The same upper bound rules out crossing four
through dimension fifty. These results concern only the original simplex.
-/

public section

namespace TauCeti.SieveMaynard

open Real

private theorem comparison {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    x / (x - 1) * log x ≤ y / (y - 1) * log y := by
  have h₁ : 0 < x := one_pos.trans hx
  have hy := hx.trans_le hxy
  have h₂ : 0 < y := h₁.trans_le hxy
  have ht := one_sub_inv_le_log_of_pos (div_pos h₂ h₁)
  rw [inv_div, log_div h₂.ne' h₁.ne'] at ht
  have hs : y - x ≤ y * (log y - log x) := by
    linarith only [mul_le_mul_of_nonneg_left ht h₂.le, mul_div_cancel₀ x h₂.ne']
  have ha := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₁) (sub_nonneg.mpr hxy)
  have hb := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx.le)
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  field_simp
  linarith only [ha, hb]

private theorem bound {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    maynardM k ≤ n / (n - 1 : ℝ) * log n := by
  apply (maynardM_le_log hk).trans
  exact comparison (by exact_mod_cast show 1 < k from hk) (by exact_mod_cast hn)

/-- The original simplex cannot cross the threshold two in four or fewer dimensions. -/
theorem maynardM_lt_two_of_le_four {k : ℕ} (hk : k ≤ 4) : maynardM k < 2 := by
  by_cases h : 2 ≤ k
  · refine (bound h hk).trans_lt ?_
    have hl : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
    norm_num
    linarith only [hl, log_two_lt_d9]
  exact (maynardM_le k).trans_lt (by exact_mod_cast lt_of_not_ge h)

private def six (u : ℕ × ℕ) : ℚ := if u.1 = 0 then 1 else 10

/-- The affine function `1 + 10 (1 - ∑ tᵢ)` gives a strict improvement over the
single power `1 - ∑ tᵢ`, whose ratio in dimension six is exactly two. -/
theorem maynardM_six_ge : (107 / 52 : ℝ) ≤ maynardM 6 := by
  have hi : gramForm (maynardGramI 6) (maynardMonomials 1) six = 13 / 1260 := by
    decide +kernel
  have hj : gramForm (maynardGramJ 6) (maynardMonomials 1) six = 107 / 5040 := by
    decide +kernel
  have h := maynardGram_ratio_le_maynardM
    (ne_of_eq_of_ne hi (by norm_num)) (ne_of_eq_of_ne hj (by norm_num))
  rw [hi, hj] at h
  norm_num at h
  exact h

/-- Exact criterion for crossing two. Dimension five uses Maynard's polynomial,
six uses an affine function, and all larger dimensions use the unused mass. -/
theorem two_lt_maynardM_iff {k : ℕ} : 2 < maynardM k ↔ 5 ≤ k := by
  refine ⟨fun h ↦ le_of_not_gt fun h' ↦
    h.not_ge (maynardM_lt_two_of_le_four (by omega : k ≤ 4)).le, fun h ↦ ?_⟩
  rcases eq_or_lt_of_le h with rfl | h
  · exact two_lt_maynardM_five
  rcases eq_or_lt_of_le (show 6 ≤ k from h) with rfl | h
  · exact lt_of_lt_of_le (by norm_num) maynardM_six_ge
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine lt_of_lt_of_le ?_ (maynardPower_bound d 1)
  have hd : (6 : ℝ) ≤ d := by exact_mod_cast show 6 ≤ d by omega
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  linarith only [hd]

/-- The five-variable witness attains the first dimension where the supremum exceeds two. -/
theorem least_dimension_two : IsLeast {k : ℕ | 2 < maynardM k} 5 :=
  ⟨two_lt_maynardM_five, fun _ hk ↦ two_lt_maynardM_iff.mp hk⟩

private theorem log_fifty_lt : log 50 < 98 / 25 := by
  apply (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 50)).mpr
  rw [show (98 : ℝ) / 25 = 4 * 1 + (-2 / 25) by norm_num, exp_add,
    show exp (4 * 1) = exp 1 ^ 4 by simp]
  calc
    _ < (2.718 : ℝ) ^ 4 * (-2 / 25 + 1) := by norm_num
    _ ≤ _ := by
      gcongr
      · linarith only [exp_one_gt_d9]
      · exact add_one_le_exp _

/-- The unmodified simplex cannot cross four with at most fifty coordinates. -/
theorem maynardM_lt_four_of_le_fifty {k : ℕ} (hk : k ≤ 50) : maynardM k < 4 := by
  by_cases h : 2 ≤ k
  · refine (bound h hk).trans_lt ?_
    norm_num
    linarith only [log_fifty_lt]
  exact (maynardM_le k).trans_lt (by exact_mod_cast show k < 4 by omega)

/-- From 51 on, the logarithmic upper bound itself exceeds four. This makes
no claim that the variational supremum crosses four at that dimension. -/
theorem four_lt_log_bound {k : ℕ} (hk : 51 ≤ k) :
    4 < k / (k - 1 : ℝ) * log k := by
  have h : exp (200 / 51) < 51 := by
    have h₀ : exp 4 < 55 := by
      rw [show exp 4 = exp 1 ^ 4 by rw [← exp_natCast_mul]; norm_num]
      calc
        _ ≤ (2.719 : ℝ) ^ 4 := by gcongr; linarith only [exp_one_lt_d9]
        _ < _ := by norm_num
    rw [show (4 : ℝ) = 200 / 51 + 4 / 51 by norm_num, exp_add] at h₀
    linarith only [h₀, mul_le_mul_of_nonneg_left (add_one_le_exp (4 / 51))
      (exp_pos (200 / 51)).le]
  have hl : 200 / 51 < log 51 := (lt_log_iff_exp_lt (by norm_num)).mpr h
  refine lt_of_lt_of_le ?_ (comparison (by norm_num : (1 : ℝ) < 51)
    (by exact_mod_cast hk : (51 : ℝ) ≤ k))
  linarith only [hl]

end TauCeti.SieveMaynard

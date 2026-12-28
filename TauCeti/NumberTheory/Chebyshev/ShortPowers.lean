/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.Chebyshev.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher prime powers in short intervals

Use the Costa–Pereira inequalities at both endpoints. The squares are then
counted only over the interval between the square roots, and both remaining
upper bounds are at the scale of the cube root of the upper endpoint.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

private theorem psi_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : 1 ≤ v) :
    ψ v - ψ u ≤ (v - u + 1) * log v := by
  rw [psi_sub_psi_eq_sum_Ioc huv]
  have h : ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, Λ n ≤ ∑ _n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, log v := by
    refine sum_le_sum fun n hn ↦ ?_
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt ha)
    have hnv : (n : ℝ) ≤ v := (Nat.cast_le.mpr hb).trans (Nat.floor_le (hu.trans huv))
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hp hnv)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono huv)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (log_nonneg hv))
  linarith [Nat.floor_le (hu.trans huv), Nat.lt_floor_add_one u]

/-- A bound for higher prime powers depending on both endpoints. -/
theorem psi_sub_theta_change_le {x y : ℝ} (hxy : x ≤ y) (hy : 1 ≤ y) :
    ψ y - θ y - (ψ x - θ x) ≤
      (√y - √x + 1) * log (√y) + 2 * (y ^ (3 : ℝ)⁻¹) * log 4 := by
  have hs : ψ (√x) ≤ ψ x - θ x := by
    rcases le_or_gt 0 x with hx | hx
    · have h := psi_sub_theta_ge_psi_add_psi_add_psi hx
      rw [← one_div, ← sqrt_eq_rpow] at h
      linarith only [h, psi_nonneg (x ^ (3 : ℝ)⁻¹), psi_nonneg (x ^ (7 : ℝ)⁻¹)]
    · simp [sqrt_eq_zero_of_nonpos hx.le, psi_eq_zero_of_lt_two (by linarith : x < 2),
        theta_eq_zero_of_lt_two (by linarith : x < 2)]
  have ht := psi_sub_theta_le_psi_add_psi_add_psi y
  rw [← one_div, ← sqrt_eq_rpow] at ht
  have hu := psi_sub_le (sqrt_nonneg x) (sqrt_le_sqrt hxy) (one_le_sqrt.mpr hy)
  have h₀ := zero_le_one.trans hy
  have hc := psi_le_mul_log_four (rpow_nonneg h₀ (3 : ℝ)⁻¹)
  have hd := psi_mono (rpow_le_rpow_of_exponent_le hy
    (by norm_num : (5 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹))
  linarith only [hs, ht, hu, hc, hd]

/-- A convenient numerical form given an upper bound for the cube root. -/
theorem psi_sub_theta_change_le_of_cube {x y C : ℝ}
    (hxy : x ≤ y) (hy : 1 ≤ y) (hC : y ≤ C ^ 3) :
    ψ y - θ y - (ψ x - θ x) ≤ (√y - √x + 1) * log (√y) + 14 / 5 * C := by
  have h₀ := zero_le_one.trans hy
  have hc : 0 ≤ C := by
    by_contra! h
    nlinarith [sq_nonneg C, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg C) h.le]
  have hr : y ^ (3 : ℝ)⁻¹ ≤ C := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hc
    have he := Real.rpow_inv_natCast_pow h₀ (by decide : (3 : ℕ) ≠ 0)
    norm_num at he
    simpa only [one_div] using he.trans_le hC
  refine (psi_sub_theta_change_le hxy hy).trans (add_le_add_right ?_ _)
  have hl : log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hl (rpow_nonneg h₀ (3 : ℝ)⁻¹)]

end Chebyshev

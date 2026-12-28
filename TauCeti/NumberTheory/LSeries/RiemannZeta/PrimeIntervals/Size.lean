/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical estimates for the square root of the interval endpoint

Throughout the prime-gap estimates, `R` denotes the square root of the left endpoint.
We control powers of its logarithm by comparison with a scaled square root.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

theorem log_large {R : ℝ} (hR : 256 ≤ R) : 11 / 2 ≤ log R := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8)
    (show (2 : ℝ) ^ 8 ≤ R by norm_num; exact hR)
  rw [log_pow, Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]

private theorem log_plus_one_le {R : ℝ} (hr : 0 < R) (n : ℕ) :
    log R + 1 ≤ 2 * (√R / 2 ^ n) + 2 * n * log 2 - 1 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < √R / 2 ^ n)
  rw [log_div (by positivity) (by positivity), log_sqrt hr.le, log_pow] at h
  linarith

theorem log_size {R : ℝ} (hR : 256 ≤ R) : (log R + 1) ^ 2 ≤ R / 4 := by
  have ht := log_plus_one_le (by linarith : 0 < R) 3
  have hs : 16 ≤ √R := le_sqrt_of_sq_le (by norm_num; exact hR)
  norm_num at ht
  have hu : log R + 1 ≤ √R / 2 := by linarith [log_two_lt_d9]
  have h := pow_le_pow_left₀ (by linarith [log_large hR] : 0 ≤ log R + 1) hu 2
  rw [div_pow, sq_sqrt (by linarith)] at h
  linarith

theorem size_of_log {R : ℝ} (hr : 0 < R) (n : ℕ) (h : n * log 2 ≤ log R) :
    2 ^ n ≤ R := by
  apply (log_le_log_iff (by positivity) hr).mp
  rwa [log_pow]

theorem size_of_log_eighteen {R : ℝ} (hr : 0 < R) (hl : 18 ≤ log R) :
    33554432 ≤ R := by
  have ht := size_of_log hr 25 (by norm_num; linarith [log_two_lt_d9])
  norm_num at ht
  exact ht

theorem size_of_log_thirty_two {R : ℝ} (hr : 0 < R) (hl : 32 ≤ log R) :
    35184372088832 ≤ R := by
  have ht := size_of_log hr 45 (by norm_num; linarith [log_two_lt_d9])
  norm_num at ht
  exact ht

theorem log_size_eighteen {R : ℝ} (hr : 0 < R) (hl : 18 ≤ log R) :
    (log R + 1) ^ 2 ≤ R / 10000 := by
  have ht := log_plus_one_le hr 9
  have hs : 5000 ≤ √R := le_sqrt_of_sq_le (by linarith [size_of_log_eighteen hr hl])
  norm_num at ht
  have hu : log R + 1 ≤ √R / 100 := by linarith [log_two_lt_d9]
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ log R + 1) hu 2
  rw [div_pow, sq_sqrt hr.le] at h
  linarith

theorem log_size_thirty_two {R : ℝ} (hr : 0 < R) (hl : 32 ≤ log R) :
    (log R + 1) ^ 2 ≤ R / 100000000 := by
  have ht := log_plus_one_le hr 16
  have hs : 5000000 ≤ √R := le_sqrt_of_sq_le (by linarith [size_of_log_thirty_two hr hl])
  norm_num at ht
  have hu : log R + 1 ≤ √R / 10000 := by linarith [log_two_lt_d9]
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ log R + 1) hu 2
  rw [div_pow, sq_sqrt hr.le] at h
  linarith

end TauCeti.PrimeIntervals

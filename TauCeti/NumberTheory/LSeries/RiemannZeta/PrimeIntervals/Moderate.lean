/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Size
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithmic saving on the bounded range

With `L = log R ≤ 32`, choose `δ R = (7/8) L − 1/8`. The gain from
`log (δ R)` pays for the difference between `L` and the shorter step.
The remaining allowance covers the contribution of higher prime powers
and the error from trivial zeros.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

theorem log_two_pi : 179 / 100 ≤ log (2 * π) := by
  have h := log_le_log (by norm_num : 0 < (2 : ℝ) * 3)
    (mul_le_mul_of_nonneg_left pi_gt_three.le (by norm_num : (0 : ℝ) ≤ 2))
  rw [log_mul (by norm_num) (by norm_num)] at h
  linarith [log_two_gt_d9, log_three_gt_d9]

private theorem log_step_bound {L D : ℝ} (hl : 11 / 2 ≤ L) (hu : L ≤ 32)
    (hd : D = 7 / 8 * L - 1 / 8) :
    L / 8 + (if L ≤ 18 then (3 : ℝ) / 4 else 1 / 20) + 1 / 100 ≤ log D + 91 / 100 := by
  have h₂ := log_two_gt_d9
  have h₃ := log_three_gt_d9
  split_ifs with h
  · rcases le_or_gt L 12 with h' | h'
    · have ht := log_le_log (by norm_num : (0 : ℝ) < 2 * 2)
        (show (2 : ℝ) * 2 ≤ D by linarith)
      rw [log_mul (by norm_num) (by norm_num)] at ht
      linarith
    · have ht := log_le_log (by norm_num : (0 : ℝ) < 3 * 3)
        (show (3 : ℝ) * 3 ≤ D by linarith)
      rw [log_mul (by norm_num) (by norm_num)] at ht
      linarith
  · rcases le_or_gt L 26 with h₁ | h₁
    · have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2 * 3)
        (show (2 : ℝ) ^ 2 * 3 ≤ D by linarith)
      rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at ht
      linarith
    rcases le_or_gt L 28 with h₂₈ | h₂₈
    · have ht := log_le_log (by norm_num : (0 : ℝ) < 3 ^ 2 * 2)
        (show (3 : ℝ) ^ 2 * 2 ≤ D by linarith)
      rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at ht
      linarith
    · have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3 * 3)
        (show (2 : ℝ) ^ 3 * 3 ≤ D by linarith)
      rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at ht
      linarith

theorem step_size {R δ : ℝ} (hR : 256 ≤ R)
    (hd : δ * R = 7 / 8 * log R - 1 / 8) :
    0 < δ ∧ δ ≤ 1 / 20 ∧ δ * log R ≤ 1 / 4 := by
  have hl := log_large hR
  have hδ := pos_of_mul_pos_left (by linarith : 0 < δ * R) (by linarith : 0 ≤ R)
  have h : δ * log R ≤ 1 / 4 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < R)
    rw [mul_right_comm, hd]
    nlinarith [log_size hR]
  exact ⟨hδ, by nlinarith, h⟩

theorem step_weight {R δ : ℝ} (hR : 256 ≤ R) (hu : log R ≤ 32)
    (hd : δ * R = 7 / 8 * log R - 1 / 8) :
    √(1 + δ) * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) ≤
      δ * R - ((if log R ≤ 18 then 3 / 4 else 1 / 20) + 1 / 100) := by
  obtain ⟨hδ, ha, hb⟩ := step_size hR hd
  have hl := log_large hR
  have ht := log_step_bound hl hu hd
  have he := log_mul hδ.ne' (by linarith : R ≠ 0)
  have hg := one_half_lt_eulerMascheroniConstant
  have hp := log_two_pi
  let W := 1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)
  have hW : W ≤ log R := by
    have hl' : 0 ≤ log (δ * R) := log_nonneg (by linarith)
    unfold W
    linarith
  have h₁ := one_le_sqrt.mpr (by linarith : 1 ≤ 1 + δ)
  have h₂ : √(1 + δ) ≤ 1 + δ / 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hm := mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr h₁)
  unfold W at hm
  linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ log R)]

theorem step_width {x δ : ℝ} (hR : 256 ≤ √x)
    (hd : δ * √x = 7 / 8 * log (√x) - 1 / 8) :
    x * (1 + δ) * (1 + δ) ≤ x + 7 / 8 * √x * log x := by
  have hx := (sqrt_pos.mp (by linarith : 0 < √x)).le
  have hδ := (step_size hR hd).1
  have hl := log_large hR
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ δ * √x)
    (by linarith : δ * √x ≤ log (√x) + 1) 2
  have he := congrArg (fun q ↦ √x * q) hd
  rw [mul_pow, sq_sqrt hx] at hs
  rw [← mul_assoc, mul_comm (√x) δ, mul_assoc, mul_self_sqrt hx] at he
  have hg := log_size hR
  rw [log_sqrt hx] at he
  linarith only [hs, he, hg]

end TauCeti.PrimeIntervals

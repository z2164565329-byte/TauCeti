/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Step
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cost of the two outer half-intervals

The sieve bound is largest when its denominator is small. The length
of either half-interval is at least `R`, so we can use the same lower
bound for both denominators.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

theorem log_control {L : ℝ} (hL : 32 ≤ L) :
    17 / 5 ≤ log L ∧ 4 * log L + 1 ≤ L / 2 := by
  have he : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow, Nat.cast_ofNat]
  have ht := log_sub_log_le_sub_div (by norm_num : (0 : ℝ) < 32) (by linarith : 0 < L)
  constructor
  · linarith [log_two_gt_d9, log_le_log (by norm_num) hL]
  · linarith [log_two_lt_d9]

private theorem denominator {L Y : ℝ} (hL : 32 ≤ L) (hY : L ≤ Y) :
    L - (4 * log L + 1) ≤ Y - 4 * log Y - 1 := by
  have hl : 0 < L := by linarith
  have ht := (le_div_iff₀ hl).mp (log_sub_log_le_sub_div hl (hl.trans_le hY))
  nlinarith [log_le_log hl hY]

private theorem ratio_bound {L D : ℝ} (hL : 32 ≤ L) (hD : D ≤ 7 / 40 * L) :
    201 / 100 * D * L ≤ (201 / 100 * D + 71 / 100 * (4 * log L + 1)) *
      (L - (4 * log L + 1)) := by
  obtain ⟨ha, hb⟩ := log_control hL
  have ht : 201 / 100 * D ≤ 71 / 100 * (L - (4 * log L + 1)) := by linarith
  linarith only [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 4 * log L + 1)]

namespace Step

variable {R r : ℝ} (s : Step R r)

include s

theorem lower_endpoint {u : ℝ} (hu : R ^ 2 ≤ u * r) :
    10000 ≤ u ∧ R ≤ u * (r - 1) := by
  have hr := zero_lt_one.trans s.one_lt
  have hp := pos_of_mul_pos_left ((pow_pos s.pos 2).trans_le hu) hr.le
  have h₂ : R ^ 2 ≤ u * 2 := hu.trans
    (mul_le_mul_of_nonneg_left (by linarith [s.tiny]) hp.le)
  constructor
  · nlinarith [s.size]
  · apply le_of_mul_le_mul_right _ s.pos
    linarith only [h₂, hp, mul_le_mul_of_nonneg_left s.lower hp.le]

private theorem numerator {v : ℝ} (hv : 1 ≤ v) (hu : v ≤ R ^ 2 * r ^ 11) :
    v * log v ≤ R ^ 2 * (201 / 100 * log R) := by
  have hp := s.pos
  have hv' := hu.trans s.support_ratio
  have hl : log v ≤ 2 * log R + 1 / 1000000 := by
    have ht := log_le_log (zero_lt_one.trans_le hv) hv'
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at ht
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1000000)]
  calc
    _ ≤ (1 + 1 / 1000000) * R ^ 2 * (2 * log R + 1 / 1000000) :=
      mul_le_mul hv' hl (log_nonneg hv) (by positivity)
    _ = R ^ 2 * ((1 + 1 / 1000000) * (2 * log R + 1 / 1000000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [s.large]) (sq_nonneg R)

/-- Upper estimate for the sieve cost, divided by `R * (r - 1)`. -/
theorem outer_cost {u : ℝ} (hu : R ^ 2 ≤ u * r) (hv : u * r ≤ R ^ 2 * r ^ 11) :
    let v := u * r
    let y := u * (r - 1)
    let D := (r - 1) * R
    v * (r - 1) ^ 2 * log v / (log y - 4 * log (log y) - 1) ≤
      D * (201 / 100 * D + 71 / 100 * (4 * log (log R) + 1)) := by
  intro v y D
  obtain ⟨ha, hb⟩ := s.lower_endpoint hu
  have hL := s.large
  have hl : log R ≤ log y := log_le_log s.pos hb
  have hm := denominator hL hl
  have hU := (log_control hL).2
  have hD : 0 ≤ D := by unfold D; linarith [s.lower]
  have hc : 0 ≤ D * (201 / 100 * D + 71 / 100 * (4 * log (log R) + 1)) := by
    have : 0 ≤ log (log R) := log_nonneg (by linarith)
    positivity
  rw [div_le_iff₀ (by linarith)]
  have hv' : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ u) s.one_lt.le
  calc
    _ ≤ R ^ 2 * (201 / 100 * log R) * (r - 1) ^ 2 := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (s.numerator hv' hv) (sq_nonneg _)
    _ = D * (201 / 100 * D * log R) := by unfold D; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (ratio_bound hL
        (show D ≤ 7 / 40 * log R by unfold D; linarith [s.shift])) hD).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hm hc

end Step

end TauCeti.PrimeIntervals

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Step
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Powers
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Moderate
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A single geometric window through exp(64)

The loss at the zeros is paid for using the logarithm in the step size.
Higher prime powers contribute less than the remaining mass.
-/

public section

open Real Finset
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti.PrimeIntervals

open LFunctions PrimitiveDirichletCharacter

private theorem psi_single {x δ : ℝ} (h : RiemannHypothesis)
    (hx : 65536 ≤ x) (hδ : δ * √x = 7 / 8 * log (√x) - 1 / 8) (hu : log (√x) ≤ 32) :
    (if log (√x) ≤ 18 then 3 / 4 else 1 / 20) * √x < ψ (x * (1 + δ) * (1 + δ)) - ψ x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨hd, hd', _⟩ := step_size hR hδ
  have ht := norm_rieszRemainder_geometric_le_of_riemannHypothesis h (by linarith : 1 ≤ x)
    hd.le
  have hm := rieszRemainder_re_le_psi_geometric x (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  have hmain := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log
    (show 0 ≤ 1 + δ by positivity)) (mul_nonneg hx₀.le hd.le)
  rw [add_sub_cancel_left] at hmain
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  rw [sqrt_mul hx₀.le] at hre
  have hw := mul_le_mul_of_nonneg_left (step_weight hR hu hδ)
    (show 0 ≤ δ * √x by positivity)
  have he : δ * √x * (δ * √x) = x * δ * δ := by
    rw [← sq, mul_pow, sq_sqrt hx₀.le]
    ring
  rw [mul_sub (δ * √x), he] at hw
  have hg : (2 + 2 * (1 + δ)) / x ^ 2 < δ * √x / 100 := by
    refine lt_of_lt_of_le (b := 1 / 100) ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · linarith [log_large hR]
  rw [mul_add] at hw
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hre, hm, hw, hg, hmain]

/-- The contribution of primes is positive throughout the intermediate range. -/
theorem theta_single (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x)
    (hu : log (√x) ≤ 32) :
    θ x < θ (x + 7 / 8 * √x * log x) := by
  have hp : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  let δ := (7 / 8 * log (√x) - 1 / 8) / √x
  have he : δ * √x = 7 / 8 * log (√x) - 1 / 8 := div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne'
  have hψ := (psi_single h hx he hu).trans_le
    (sub_le_sub_right (Chebyshev.psi_mono (step_width hR he)) _)
  have hw : x + 7 / 8 * √x * log x ≤ x + 2 * √x * log (√x) := by
    rw [log_sqrt hp.le]
    linarith [mul_nonneg (sqrt_nonneg x) hl.le]
  have hb := powers_single hR (by linarith [mul_nonneg (sqrt_nonneg x) hl.le]) hw
  linarith only [hb, hψ]

/-- Strict growth of the Chebyshev theta function gives a prime in the interval. -/
theorem exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y)
    (h : θ x < θ y) : ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  have hc := (div_pos (sub_pos.mpr h) (log_pos hy)).trans_le
    (Chebyshev.theta_sub_theta_div_log_le_card le_rfl hy)
  obtain ⟨q, hq⟩ := card_pos.mp (Nat.cast_pos.mp hc)
  obtain ⟨hm, hp⟩ := mem_filter.mp hq
  obtain ⟨hlq, hqu⟩ := mem_Ioc.mp hm
  exact ⟨q, hp, (Nat.floor_lt hx).mp hlq, (Nat.le_floor_iff (by linarith)).mp hqu⟩

end TauCeti.PrimeIntervals

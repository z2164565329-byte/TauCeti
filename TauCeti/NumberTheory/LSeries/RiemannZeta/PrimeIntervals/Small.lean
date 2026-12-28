/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A prime in the forward interval up to 65536

Each step from `p` to a prime `q` uses the integer part of `log₂ (p^4)` to
certify a lower bound on the permitted length. The chain starts at the
composite number 4, and consecutive steps may skip intermediate primes.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

private noncomputable def covers (p : ℕ) : List ℕ → Bool
  | [] => decide (65536 ≤ p)
  | q :: qs => decide ((2 ≤ q ∧ q.minFac = q) ∧
      (48 * (q - p)) ^ 2 ≤ p * (7 * Nat.log2 (p ^ 4)) ^ 2) &&
      covers q qs

private theorem step {p q : ℕ} {x : ℝ} (hpx : p ≤ x) (hxq : x < q) (hp : 1 ≤ p)
    (hgap : (48 * (q - p)) ^ 2 ≤ p * (7 * Nat.log2 (p ^ 4)) ^ 2) :
    (q : ℝ) ≤ x + 7 / 8 * √x * log x := by
  let k := Nat.log2 (p ^ 4)
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpq : p ≤ q := Nat.cast_le (α := ℝ) |>.mp (hpx.trans hxq.le)
  have hl : (k : ℝ) / 6 ≤ log x := by
    have hpow : 2 ^ k ≤ p ^ 4 := Nat.log2_self_le (by positivity)
    have hl' := log_le_log (by positivity : 0 < (2 : ℝ) ^ k)
      (show (2 : ℝ) ^ k ≤ (p : ℝ) ^ 4 by exact_mod_cast hpow)
    rw [log_pow, log_pow, Nat.cast_ofNat] at hl'
    have ht : (k : ℝ) * (2 / 3) ≤ k * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
    linarith [log_le_log (by linarith) hpx]
  have hd : (q : ℝ) - p ≤ 7 / 8 * √p * (k / 6 : ℝ) := by
    have hg : (48 * ((q - p : ℕ) : ℝ)) ^ 2 ≤ p * (7 * (k : ℝ)) ^ 2 := by
      exact_mod_cast hgap
    rw [Nat.cast_sub hpq] at hg
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    linarith
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hpx)
    (by norm_num : (0 : ℝ) ≤ 7 / 8)) hl (by positivity) (by positivity)
  linarith

private theorem covers.sound {p : ℕ} {qs : List ℕ} (h : covers p qs = true)
    {x : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hx : x < 65536) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + 7 / 8 * √x * log x := by
  induction qs generalizing p with
  | nil =>
    simp only [covers, decide_eq_true_eq] at h
    exact absurd (hpx.trans_lt hx) (not_lt.mpr (by exact_mod_cast h))
  | cons q qs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    have hq := Nat.prime_def_minFac.mpr h.1.1
    rcases lt_or_ge x (q : ℝ) with ht | ht
    · exact ⟨q, hq, ht, step hpx ht hp h.1.2⟩
    · exact ih h.2 hq.one_lt.le ht

/-- A finite prime chain gives the factor seven eighths on the initial interval. -/
theorem small {x : ℝ} (h : 4 ≤ x) (hx : x < 65536) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + 7 / 8 * √x * log x := by
  have hc : covers 4
      [5, 7, 11, 17, 23, 31, 43, 61, 83, 113,
       151, 199, 257, 331, 409, 509, 619, 751, 887, 1051,
       1237, 1447, 1669, 1913, 2179, 2477, 2803, 3137, 3511, 3917,
       4339, 4799, 5281, 5791, 6329, 6907, 7523, 8167, 8839, 9551,
       10289, 11071, 11867, 12721, 13597, 14503, 15467, 16453, 17497, 18553,
       19661, 20809, 22003, 23227, 24509, 25819, 27143, 28517, 29959, 31397,
       32917, 34501, 36109, 37747, 39443, 41203, 43003, 44843, 46723, 48677,
       50671, 52697, 54767, 56873, 59063, 61291, 63559, 65867] = true := by decide +kernel
  exact covers.sound hc (by decide) (by simpa using h) hx

end TauCeti.PrimeIntervals

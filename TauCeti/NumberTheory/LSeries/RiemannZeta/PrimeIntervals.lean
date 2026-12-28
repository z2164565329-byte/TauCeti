/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Initial
public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Ten
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intervals of length (7/8) √x log x under the Riemann hypothesis

For every real `x ≥ 4` there is a prime strictly greater than `x` at
distance at most `(7/8) √x log x`. In particular this implies the
Carneiro–Milinovich–Soundararajan interval and consecutive gap bounds
with coefficient `22/25`. The only analytic hypothesis is RH.

We use an eleven-point comparison of geometric differences of the first
Riesz sum for large `x`, one geometric difference in the intermediate
range and a finite certificate on `[4,65536)`.

## References

* E. Carneiro, M. B. Milinovich and K. Soundararajan, *Fourier optimization
  and prime gaps*, Theorem 5, arXiv:1708.04122.
-/

public section

open Real

namespace TauCeti

/-- A prime strictly to the right, including when the starting point is a prime. -/
theorem exists_prime_seven_eighths (h : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 / 8 * √x * log x := by
  rcases le_total x (exp 64) with hu | hl
  · exact PrimeIntervals.initial h hx hu
  · exact PrimeIntervals.large h hl

/-- Consecutive prime gaps from the prime 5 onwards. -/
theorem primeGap_seven_eighths (h : RiemannHypothesis)
    (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ 7 / 8 * √p * log p := by
  let p := Nat.nth Nat.Prime n
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from hp)
  obtain ⟨q, hq, hpq, hd⟩ := exists_prime_seven_eighths h hp'
  have hc : n + 1 ≤ Nat.count Nat.Prime q :=
    (Nat.primeCounting_nth_prime n).ge.trans
      (Nat.count_monotone _ (Nat.succ_le_of_lt (by exact_mod_cast hpq : p < q)))
  have hnext := (Nat.nth_monotone Nat.infinite_setOfPred_prime hc).trans_eq (Nat.nth_count hq)
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hd)

private theorem enlarge {x : ℝ} (hx : 4 ≤ x) :
    7 / 8 * √x * log x ≤ 22 / 25 * √x * log x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _))
    (log_nonneg (by linarith))

/-- **Carneiro–Milinovich–Soundararajan, Theorem 5**, interval version. -/
theorem carneiro_milinovich_soundararajan (h : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + 22 / 25 * √x * log x := by
  obtain ⟨p, hp, h₁, h₂⟩ := exists_prime_seven_eighths h hx
  exact ⟨p, hp, h₁.le, h₂.trans (add_le_add_right (enlarge hx) _)⟩

/-- **Carneiro–Milinovich–Soundararajan, Theorem 5**, consecutive gaps. -/
theorem carneiro_milinovich_soundararajan_gap (h : RiemannHypothesis)
    (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ 22 / 25 * √p * log p :=
  (primeGap_seven_eighths h n hp).trans (enlarge (by
    exact_mod_cast (show 4 ≤ Nat.nth Nat.Prime n from hp)))

private theorem below_five {x : ℝ} (hx : 2 ≤ x) (hx' : x < 5) :
    ∃ p : ℕ, p.Prime ∧ x - 7 / 8 * √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 3 with h | h
  · refine ⟨2, Nat.prime_two, ?_, by simpa⟩
    have hl : 24 / 35 ≤ log x := by linarith [log_two_gt_d9, log_le_log (by norm_num) hx]
    have hd : 5 / 3 * (x - 2) < √x := lt_sqrt_of_sq_lt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)])
    norm_num
    linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)]
  refine ⟨3, Nat.prime_three, ?_, by simpa⟩
  norm_num
  rcases lt_or_ge x 4 with hu | hl
  · have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3)
      (show (2 : ℝ) ^ 3 ≤ x ^ 2 by nlinarith)
    rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at ht
    have hh : 1 ≤ log x := by linarith [log_two_gt_d9]
    have hr : 3 / 2 ≤ √x := le_sqrt_of_sq_le (by linarith)
    linarith [mul_le_mul hr hh zero_le_one (sqrt_nonneg _)]
  · have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ x by linarith)
    rw [log_pow, Nat.cast_ofNat] at ht
    have hh : 4 / 3 ≤ log x := by linarith [log_two_gt_d9]
    have hr : 2 ≤ √x := le_sqrt_of_sq_le (by linarith)
    linarith [mul_le_mul hr hh (by norm_num) (sqrt_nonneg _)]

/-- A prime at or below every real starting point from two onwards, within
the same seven-eighths bound. -/
theorem exists_prime_seven_eighths_left (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 7 / 8 * √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 5 with hlt | hge
  · exact below_five hx hlt
  let z := x - 7 / 8 * √x * log x
  rcases lt_or_ge z 4 with hz | hz
  · exact ⟨5, Nat.prime_five, by simpa using (show z < (5 : ℝ) by linarith), by simpa⟩
  obtain ⟨p, hp, hpz, hle⟩ := exists_prime_seven_eighths h hz
  have hl := log_nonneg (show 1 ≤ z by linarith)
  have hzx : z ≤ x :=
    sub_le_self x (mul_nonneg (by positivity) (log_nonneg (by linarith)))
  have hm := mul_le_mul (sqrt_le_sqrt hzx) (log_le_log (by linarith) hzx) hl (sqrt_nonneg _)
  exact ⟨p, hp, hpz, hle.trans (by unfold z at *; linarith only [hm])⟩

end TauCeti

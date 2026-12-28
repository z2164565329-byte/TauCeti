/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Single
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Small

/-!
# The seven-eighths bound through exp(64)

A finite certificate covers the initial range. One geometric window takes
over from 65536 all the way through exp(64).
-/

public section

open Real

namespace TauCeti.PrimeIntervals

/-- With RH alone, the interval with coefficient seven eighths works up to exp(64). -/
theorem initial (h : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) (hu : x ≤ exp 64) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + 7 / 8 * √x * log x := by
  rcases lt_or_ge x 65536 with hlt | hge
  · exact small hx hlt
  have hp : 0 < x := by linarith
  have hl : log (√x) ≤ 32 := by
    rw [log_sqrt hp.le]
    linarith [(log_le_iff_le_exp hp).mpr hu]
  have hlog := log_pos (by linarith : 1 < x)
  exact exists_prime_of_theta_lt hp.le
    (by linarith [mul_pos (sqrt_pos.mpr hp) hlog]) (theta_single h hge hl)

end TauCeti.PrimeIntervals

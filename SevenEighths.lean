/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Main
public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals

/-!
# Seven-eighths prime gaps from the published Lean proof of RH

This file instantiates the interval theorems with `riemannHypothesis`
from the Lean community's Riemann hypothesis library. The proof of RH is
due to Levent Alpöge with Claude. Our contribution is the application
to explicit intervals between primes.
-/

public section

open Real

namespace SevenEighths

/-- To the right of every real point from four onwards there is a strictly
larger prime, at distance at most `(7/8) √x log x`. -/
theorem next_prime {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 / 8 * √x * log x :=
  TauCeti.exists_prime_seven_eighths riemannHypothesis hx

/-- The gap to the successor of any prime from five onwards. -/
theorem consecutive_gap (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ 7 / 8 * √p * log p :=
  TauCeti.primeGap_seven_eighths riemannHypothesis n hp

/-- The corresponding interval at or below a point from two onwards. -/
theorem previous_prime {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 7 / 8 * √x * log x < p ∧ (p : ℝ) ≤ x :=
  TauCeti.exists_prime_seven_eighths_left riemannHypothesis hx

/-- The interval in Theorem 5 of Carneiro, Milinovich and Soundararajan. -/
theorem carneiro_milinovich_soundararajan {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + 22 / 25 * √x * log x :=
  TauCeti.carneiro_milinovich_soundararajan riemannHypothesis hx

end SevenEighths

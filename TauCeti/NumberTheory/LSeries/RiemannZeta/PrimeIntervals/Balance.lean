/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Budget
public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Eleven
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Moderate
import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Geometric
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The eleven lower bounds cannot all hold

After division by the step size, the sum of the eleven bounds has a term
linear in `log R` and a loss linear in `log (log R)`. The value of the
zero sum at one carries a saving of the same logarithmic order.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

open LFunctions ZetaZeroDifference

/-- Common lower bound per unit step before paying for the two outer wings. -/
@[expose] noncomputable def height (R r : ℝ) : ℝ := (r - 1) * R - 1 / 200

/-- The normalized cost of the outer half of an endpoint triangle. -/
@[expose] noncomputable def cost (R r : ℝ) : ℝ :=
  201 / 100 * ((r - 1) * R) + 71 / 100 * (4 * log (log R) + 1)

namespace Step

variable {R r : ℝ} (s : Step R r)

include s

theorem cost_nonneg : 0 ≤ cost R r := by
  unfold cost
  linarith only [s.lower, (log_control s.large).1]

private theorem weight :
    1 + 5 * (r - 1) / 2 - log (r - 1) - eulerMascheroniConstant - log (2 * π) ≤
      log R - log (log R) + 3 / 4 := by
  have hd := sub_pos.mpr s.one_lt
  have hR := s.pos
  have hL : 0 < log R := by linarith only [s.large]
  have hl := log_le_log hL
    (show log R ≤ 6 * ((r - 1) * R) by linarith only [s.shift, s.large])
  rw [log_mul (by norm_num) (by positivity), log_mul hd.ne' hR.ne'] at hl
  have h6 : log 6 ≤ 2 := by
    rw [show (6 : ℝ) = 3 / 2 * 2 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), log_two_lt_d9]
  linarith only [hl, h6, s.tiny, one_half_lt_eulerMascheroniConstant, log_two_pi]

theorem at_one_le :
    zetaZeroDifference r 1 ≤ (r - 1) * (log R - log (log R) + 3 / 4) := by
  have hd := sub_nonneg.mpr s.one_lt.le
  have hr : 0 < r := zero_lt_one.trans s.one_lt
  have h := rieszZeroSeries_zeta_weight_le hd
  dsimp only at h
  rw [show 1 + (r - 1) = r by ring] at h
  rw [at_one, normalizedZetaZeroSeries, mul_assoc, mul_div_cancel₀ _ (sqrt_pos.mpr hr).ne']
  exact h.trans (mul_le_mul_of_nonneg_left s.weight hd)

/-- Contradiction from an empty interval comprising ten consecutive steps. -/
theorem exclude (h : RiemannHypothesis)
    (hmid : ∀ i : ℕ, 1 ≤ i → i ≤ 9 →
      (r - 1) * height R r ≤ zetaZeroDifference r (R ^ 2 * r ^ i))
    (hleft : (r - 1) * (height R r - cost R r) ≤ zetaZeroDifference r (R ^ 2))
    (hright : (r - 1) * (height R r - cost R r) ≤
      zetaZeroDifference r (R ^ 2 * r ^ 10)) : False := by
  have hd := sub_pos.mpr s.one_lt
  have he := eleven h s.one_lt.le (s.pow_bound 37 le_rfl).2
    (B := (r - 1) * cost R r) hmid (by rwa [← mul_sub]) (by rwa [← mul_sub])
  have hnum :
      10484 * (log R - log (log R) + 3 / 4) + 114784 * (r - 1) <
        65232 * height R r - 2616 * cost R r := by
    unfold height cost
    linarith only [s.shift, s.large, s.tiny, (log_control s.large).1]
  linarith only [he, s.at_one_le, mul_lt_mul_of_pos_left hnum hd]

end Step

end TauCeti.PrimeIntervals

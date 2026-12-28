/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Balance
public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Wings
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Powers

/-!
# A lower bound on a single zero difference

A zero difference measures the deficit of the weighted primes from their
main term. Separate the cost `b` of primes in the outer halves from the
uniform errors for higher powers, the gamma term and the logarithm.
-/

public section

open Real Chebyshev

namespace TauCeti.PrimeIntervals

open LFunctions ZetaZeroDifference

private theorem gamma_at {y : ℝ} (hy : 10000 ≤ y) :
    |(rieszGammaCorrection 2 2 y).re| ≤ 1 / 100000000 := by
  have h₁ : ‖rieszGammaCorrection 2 2 1‖ ≤ 1 := by
    rw [rieszGammaCorrection_two le_rfl, Complex.norm_real, Real.norm_eq_abs,
      log_one, sub_self, zero_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    exact abs_le.mpr ⟨by linarith [log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_rieszGammaCorrection_le (by norm_num) (by norm_num) (by linarith : 1 ≤ y)).trans ?_
  calc
    _ ≤ 1 * (10000 : ℝ) ^ (-(2 : ℝ)) :=
      mul_le_mul h₁ (rpow_le_rpow_of_nonpos (by norm_num) hy (by norm_num))
        (rpow_nonneg (by linarith) _) zero_le_one
    _ = _ := by rw [rpow_neg (by norm_num), rpow_two]; norm_num

private theorem gamma_small {u r : ℝ} (hu : 10000 ≤ u) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    rieszGammaDrop 2 2 r u ≤ 1 / 10000 := by
  have hr₀ := zero_le_one.trans hr
  have hv := hu.trans (le_mul_of_one_le_right (by linarith) hr)
  have hw := hv.trans (le_mul_of_one_le_right (by linarith) hr)
  unfold rieszGammaDrop
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (gamma_at hv)).2
    (show 0 ≤ 1 + r by linarith), (abs_le.mp (gamma_at hw)).1,
    mul_le_mul_of_nonneg_left (abs_le.mp (gamma_at hu)).1 hr₀, hr']

namespace Step

variable {R r : ℝ} (s : Step R r)

include s

private theorem log_step : (r - 1) * R - 1 / 1000 ≤ R * log r := by
  have hr := zero_lt_one.trans s.one_lt
  have h₁ := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hr.le) s.pos.le
  have h₂ := mul_le_mul s.upper (log_le_sub_one_of_pos hr) (log_nonneg s.one_lt.le)
    (show 0 ≤ log R by linarith only [s.large])
  linarith only [h₁, h₂, s.tiny_log]

theorem wings {u : ℝ} (hu : R ^ 2 ≤ u * r) (hv : u * r ≤ R ^ 2 * r ^ 11) :
    weightedPrimeSum u (u * r) (fun p ↦ r * (p - u) / p) ≤ (r - 1) * R * cost R r ∧
    weightedPrimeSum u (u * r) (fun p ↦ (u * r - p) / p) ≤ (r - 1) * R * cost R r := by
  obtain ⟨hu₀, hl⟩ := s.lower_endpoint hu
  have h := both_wings (by linarith : 1 ≤ u) s.one_lt.le
    (s.large.trans (log_le_log s.pos hl))
  exact ⟨h.1.trans (s.outer_cost hu hv), h.2.trans (s.outer_cost hu hv)⟩

/-- A budget for the two weighted prime sums gives a lower bound on the
zero difference at the center of the triangle. -/
theorem local_bound {u b : ℝ} (hu : R ^ 2 ≤ u * r) (hv : u * r * r ≤ R ^ 2 * r ^ 11)
    (hb : 0 ≤ b)
    (hp : weightedPrimeSum u (u * r) (fun p ↦ r * (p - u) / p) +
      weightedPrimeSum (u * r) (u * r * r) (fun p ↦ (u * r * r - p) / p) ≤
        (r - 1) * R * b) :
    (r - 1) * (height R r - b) ≤ zetaZeroDifference r (u * r) := by
  have hu₀ := (s.lower_endpoint hu).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₂ := zero_le_one.trans hu₁
  have hr := s.one_lt.le
  have hd := sub_nonneg.mpr hr
  have h₁ := le_mul_of_one_le_right hu₂ hr
  have h₂ := le_mul_of_one_le_right (hu₂.trans h₁) hr
  have h₃ := h₁.trans h₂
  have ht : R ≤ √(u * r) := le_sqrt_of_sq_le hu
  have ht₀ := s.pos.trans_le ht
  have hpow := powers_extended s.pos s.large h₃ (hu₁.trans h₃)
    (hv.trans (s.support_ratio.trans (by linarith [sq_nonneg R])))
    (s.support_lower hu) (s.support_upper hv)
  have hγ := gamma_small hu₀ hr (by linarith only [s.tiny])
  have hlog := s.log_step.trans (mul_le_mul_of_nonneg_right ht (log_nonneg hr))
  have main := mul_le_mul_of_nonneg_left hlog (mul_nonneg ht₀.le hd)
  have hsq : √(u * r) * (r - 1) * (√(u * r) * log r) = u * (r - 1) * r * log r := by
    rw [show √(u * r) * (r - 1) * (√(u * r) * log r) =
      √(u * r) ^ 2 * (r - 1) * log r by ring, sq_sqrt (hu₂.trans h₁)]
    ring
  rw [hsq] at main
  have hcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hd)
    (show 0 ≤ 1 / 250 + b by positivity)
  have he := prime_identity hr hu₁
  have htnt := rieszSum_vonMangoldt_triangle_le hu₂ hr
  dsimp only at he htnt
  apply le_of_mul_le_mul_left _ ht₀
  unfold height
  linarith only [main, hcost, he, htnt, hγ, hp, mul_le_mul_of_nonneg_left hpow hd, s.lower]

end Step

end TauCeti.PrimeIntervals

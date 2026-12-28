/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.Chebyshev.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Triangle

/-!
# Prime contributions to a geometric second difference

Keep the two sums over primes separate. One or both may vanish on a
prime-free interval. Higher prime powers are charged only the maximum
of the weight times the increase in `ψ - θ` over the whole interval.
-/

public section

open Real Finset
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- The sum over primes in `(u,v]`, with weight `w` in addition to the logarithm. -/
@[expose] noncomputable def weightedPrimeSum (u v : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, log p * w p

/-- In a prime-free interval every weighted prime sum vanishes. -/
theorem weightedPrimeSum_eq_zero {u v : ℝ} (h : ∀ p : ℕ, p.Prime → u < p → v < p)
    (w : ℝ → ℝ) : weightedPrimeSum u v w = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hm, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
  exact False.elim ((not_le_of_gt (h p hpr (lt_of_not_ge fun h' ↦
    hl.not_ge (Nat.le_floor h')))) ((Nat.le_floor_iff' hpr.ne_zero).mp hu))

/-- A one-sided comparison of weighted von Mangoldt and prime sums. -/
theorem weighted_vonMangoldt_le {u v M : ℝ} (huv : u ≤ v) {w : ℝ → ℝ}
    (h : ∀ t ∈ Set.Ioc u v, 0 < t → w t ≤ M) :
    ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, Λ n * w n ≤
      M * (ψ v - θ v - (ψ u - θ u)) + weightedPrimeSum u v w := by
  rw [show ψ v - θ v - (ψ u - θ u) = ψ v - ψ u - (θ v - θ u) by ring,
    psi_sub_psi_eq_sum_Ioc huv, theta_sub_theta_eq_sum_Ioc huv,
    weightedPrimeSum, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn ↦ ?_
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime]
  simp only [ite_eq_right hp, sub_zero, add_zero, mul_comm M]
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hn₀ := (Nat.zero_le _).trans_lt hl
  exact mul_le_mul_of_nonneg_left (h n ⟨lt_of_not_ge fun h' ↦ hl.not_ge (Nat.le_floor h'),
    (Nat.le_floor_iff' hn₀.ne').mp hu⟩ (Nat.cast_pos.mpr hn₀)) ArithmeticFunction.vonMangoldt_nonneg

end Chebyshev

namespace TauCeti

open Chebyshev

/-- The prime terms on the two sides of a geometric second difference of first
Riesz sums have linear numerators and a common denominator equal to the prime. -/
theorem rieszSum_vonMangoldt_triangle_le {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    let S := fun t ↦ (rieszSum (fun n ↦ (Λ n : ℂ)) t).re
    S (x * r * r) - (1 + r) * S (x * r) + r * S x ≤
      (r - 1) * (ψ (x * r * r) - θ (x * r * r) - (ψ x - θ x)) +
        weightedPrimeSum x (x * r) (fun p ↦ r * (p - x) / p) +
        weightedPrimeSum (x * r) (x * r * r) (fun p ↦ (x * r * r - p) / p) := by
  intro S
  have hy := le_mul_of_one_le_right hx hr
  have hz := le_mul_of_one_le_right (hx.trans hy) hr
  have he := congrArg Complex.re (rieszSum_triangle (fun n ↦ (Λ n : ℂ)) hy hz
    (t := r) (by ring))
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_sum,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    add_zero, zero_mul, mul_zero, sub_zero] at he
  have h₁ := weighted_vonMangoldt_le (w := fun p ↦ r * (p - x) / p) (M := r - 1) hy
    (fun p hp hp₀ ↦ (div_le_iff₀ hp₀).mpr (by linarith [hp.2]))
  have h₂ := weighted_vonMangoldt_le (w := fun p ↦ (x * r * r - p) / p) (M := r - 1) hz
    (fun p hp hp₀ ↦ (div_le_iff₀ hp₀).mpr (by
      linarith [mul_le_mul_of_nonneg_right hp.1.le (zero_le_one.trans hr)]))
  dsimp only [S]
  rw [he]
  linarith only [h₁, h₂]

end TauCeti

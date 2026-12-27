/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Admissible.Sets
public import TauCeti.NumberTheory.Maynard.Thresholds
import Mathlib.Tactic.Linarith

/-!
# The smallest diameter allowed by Maynard's original two-prime criterion

This is the numerical and combinatorial part of Proposition 4.2 of J. Maynard,
*Small gaps between primes*. Allow any real distribution parameter strictly
between zero and one. The parameter here is a number, with no hypothesis about
the distribution of primes. We do not assert that a particular level holds.
-/

public section

namespace TauCeti.SieveMaynard

open Finset Set

/-- The original simplex bound can force two primes at some nominal level
below one exactly when there are at least five shifts. -/
theorem exists_level_two_iff {k : ℕ} :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1, 1 < θ * maynardM k / 2) ↔ 5 ≤ k := by
  rw [← two_lt_maynardM_iff]
  constructor
  · rintro ⟨θ, hθ, h⟩
    linarith only [h, mul_le_mul_of_nonneg_right hθ.2.le (maynardM_nonneg k)]
  · intro h
    have hp : 0 < maynardM k := by linarith
    obtain ⟨θ, hl, hu⟩ := exists_between ((div_lt_one hp).mpr h)
    exact ⟨θ, ⟨lt_trans (by positivity) hl, hu⟩, by linarith only [(div_lt_iff₀ hp).mp hl]⟩

/-- Allowing arbitrary simplex weights and any distribution parameter below one
leaves exactly these two admissible patterns in a span of twelve. -/
theorem extremal_patterns (H : Finset ℕ) (a : ℕ) :
    IsAdmissible H ∧ (∃ θ ∈ Set.Ioo (0 : ℝ) 1, 1 < θ * maynardM #H / 2) ∧
      (∀ x ∈ H, a ≤ x ∧ x ≤ a + 12) ↔
      H = ({0, 2, 6, 8, 12} : Finset ℕ).image (· + a) ∨
      H = ({0, 4, 6, 10, 12} : Finset ℕ).image (· + a) := by
  rw [exists_level_two_iff]
  exact isAdmissible_in_twelve_iff H a

/-- Twelve is the exact minimum for the diameter in this numerical criterion.
The width is measured by all ordered pairs, without normalizing the left endpoint. -/
theorem least_diameter_two :
    IsLeast {D : ℕ | ∃ H : Finset ℕ, IsAdmissible H ∧
      (∃ θ ∈ Set.Ioo (0 : ℝ) 1, 1 < θ * maynardM #H / 2) ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≤ y + D} 12 := by
  constructor
  · exact ⟨{0, 2, 6, 8, 12}, isAdmissible_zero_two_six_eight_twelve,
      exists_level_two_iff.mpr (by decide), by decide +kernel⟩
  · rintro D ⟨H, hH, hθ, hw⟩
    obtain ⟨a, ha, b, hb, hd⟩ := hH.exists_add_twelve_le (exists_level_two_iff.mp hθ)
    exact Nat.le_of_add_le_add_left (hd.trans (hw b hb a ha))

/-- A distribution parameter at most one half requires at least 51 shifts. -/
theorem fifty_one_le_of_half_level {k : ℕ} {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (h : 1 < θ * maynardM k / 2) : 51 ≤ k := by
  by_contra! hk
  have hu := maynardM_lt_four_of_le_fifty (show k ≤ 50 from Nat.le_of_lt_succ hk)
  linarith only [h, hu, mul_le_mul_of_nonneg_right hθ (maynardM_nonneg k)]

end TauCeti.SieveMaynard

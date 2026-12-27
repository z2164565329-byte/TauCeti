/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Admissible.Mirror
public import TauCeti.NumberTheory.Maynard.Diameter
import Mathlib.Tactic.Linarith

/-!
# The gap between the original simplex criterion at level one half and 246

Maynard's original numerical test (Proposition 4.2 of *Small gaps between primes*)
would require at least 51 shifts at distribution parameter at most one half.
In this range, even the best admissible placement needs diameter at least 252.

This obstruction concerns a specific sufficient criterion. It does not apply to
the modified sieve used by Polymath, nor is it a lower bound for actual prime gaps.
-/

public section

namespace TauCeti.SieveMaynard

open Finset

/-- Width 252 is necessary for the unmodified criterion at level at most one half.
No claim of sufficiency at 252 is made. -/
theorem diameter_ge_252_of_half_level {H : Finset ℕ} (ha : IsAdmissible H)
    {θ : ℝ} (hθ : θ ≤ 1 / 2) (h : 1 < θ * maynardM #H / 2) :
    ∃ a ∈ H, ∃ b ∈ H, a + 252 ≤ b :=
  Diameter.fifty_one.separated H ha (fifty_one_le_of_half_level hθ h)

/-- In every admissible window of width 246 the original test falls strictly
short of the two-prime threshold, even after optimizing over simplex weights. -/
theorem below_threshold_at_246 {H : Finset ℕ} (ha : IsAdmissible H)
    (hw : ∀ x ∈ H, ∀ y ∈ H, x ≤ y + 246) {θ : ℝ} (hθ : θ ≤ 1 / 2) :
    θ * maynardM #H / 2 < 1 := by
  have hc : #H ≤ 50 := by
    by_contra! h
    obtain ⟨a, hx, b, hy, hd⟩ := Diameter.fifty_one.separated H ha h
    have := hw b hy a hx
    omega
  have hm := maynardM_lt_four_of_le_fifty hc
  have he := mul_le_mul_of_nonneg_right hθ (maynardM_nonneg #H)
  exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (he.trans_lt (by linarith only [hm]))

namespace Diameter

/-- The three exact diameters and the counts modulo translation and reflection. -/
theorem polymath_counts :
    #(representatives 50 246) = 11 ∧
    #(representatives 51 252) = 11 ∧
    #(representatives 54 270) = 13 :=
  ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) fifty.representatives_card,
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) fifty_one.representatives_card,
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) fifty_four.representatives_card⟩

end Diameter

end TauCeti.SieveMaynard

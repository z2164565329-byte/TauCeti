/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Transfer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosineMajorant

/-!
# An eleven-point bound for the geometric differences of the zero sum

At the nine interior centers the same lower bound applies. At each of the
other two centers a loss of `B` is permitted. The chosen cosine polynomial
has mass 65232, and its two outer coefficients together contribute 2616.
-/

public section

open Real Finset

namespace TauCeti.PrimeIntervals

open LFunctions ZetaZeroDifference

private def p : List ℤ := [9314, 17882, 15734, 12168, 7518, 2616]

private def q : List ℤ :=
  [10484, 18615, 14470, 10505, 6899, 3884, 1501, -99, -879, -774, -41, 628, 390,
   -66, -140, -182, -104, -6, 97, 130, 75, -51, -123, -60, 35, 38, 38, 24, -6, -29,
   -36, -13, 20, 34, 9, -16, -9]

private def coeff (c : List ℤ) (n : ℕ) := c[n]?.getD 0

private theorem negative_sum :
    0 ≤ (coeff q 1 : ℝ) + ∑ j ∈ range 35, min (coeff q (j + 2) : ℝ) 0 := by
  have hn : 0 ≤ coeff q 1 + ∑ j ∈ range 35, min (coeff q (j + 2)) 0 := by decide +kernel
  exact_mod_cast hn

private theorem positive_sum :
    ∑ j ∈ range 36, max (coeff q (j + 1) : ℝ) 0 = 57392 := by
  have hp : ∑ j ∈ range 36, max (coeff q (j + 1)) 0 = 57392 := by decide +kernel
  exact_mod_cast hp

private theorem weighted (h : RiemannHypothesis) {r : ℝ} (hr : 1 ≤ r)
    (hp : r ^ 37 ≤ 2) (x : ℝ) :
    ∑ j ∈ range 6, (coeff p j : ℝ) *
      ((zetaZeroDifference r (x * r ^ j) + zetaZeroDifference r (x / r ^ j)) / 2) ≤
      10484 * zetaZeroDifference r 1 + 114784 * (r - 1) ^ 2 := by
  have hu := abs_sum_le_of_small_ratio h (x := x) hr (d := 35) hp (s := range 6)
    (P := fun j ↦ coeff p j) (Q := fun j ↦ coeff q j) CosineMajorant.abs_quintic_le
    negative_sum
  have hq : (coeff q 0 : ℝ) = 10484 := by
    exact_mod_cast (show coeff q 0 = 10484 by decide)
  rw [positive_sum, hq] at hu
  exact (le_abs_self _).trans (hu.trans (le_of_eq (by ring)))

private theorem weighted_lower (f : ℕ → ℝ) {A B : ℝ}
    (hmid : ∀ i, 1 ≤ i → i ≤ 9 → A ≤ f i)
    (hleft : A - B ≤ f 0) (hright : A - B ≤ f 10) :
    65232 * A - 2616 * B ≤
      ∑ j ∈ range 6, (coeff p j : ℝ) * ((f (5 + j) + f (5 - j)) / 2) := by
  norm_num [sum_range_succ, coeff, p, List.getElem?_cons_succ]
  linarith only [hleft, hright,
    hmid 1 (by decide) (by decide), hmid 2 (by decide) (by decide),
    hmid 3 (by decide) (by decide), hmid 4 (by decide) (by decide),
    hmid 5 (by decide) (by decide), hmid 6 (by decide) (by decide),
    hmid 7 (by decide) (by decide), hmid 8 (by decide) (by decide),
    hmid 9 (by decide) (by decide)]

/-- A lower bound on eleven successive geometric differences forces a comparable
lower bound on the zero weight at one. -/
theorem eleven (h : RiemannHypothesis) {x r A B : ℝ} (hr : 1 ≤ r)
    (hp : r ^ 37 ≤ 2)
    (hmid : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → A ≤ zetaZeroDifference r (x * r ^ i))
    (hleft : A - B ≤ zetaZeroDifference r x)
    (hright : A - B ≤ zetaZeroDifference r (x * r ^ 10)) :
    65232 * A - 2616 * B ≤ 10484 * zetaZeroDifference r 1 + 114784 * (r - 1) ^ 2 := by
  refine (weighted_lower (fun i ↦ zetaZeroDifference r (x * r ^ i)) hmid
    (by simpa using hleft) hright).trans ?_
  refine le_trans (le_of_eq ?_) (weighted h hr hp (x * r ^ 5))
  apply sum_congr rfl
  intro i hi
  have he : x * r ^ (5 - i) = x * r ^ 5 / r ^ i := by
    rw [eq_div_iff (pow_pos (by linarith : 0 < r) i).ne', mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [pow_add, ← mul_assoc, he]

end TauCeti.PrimeIntervals

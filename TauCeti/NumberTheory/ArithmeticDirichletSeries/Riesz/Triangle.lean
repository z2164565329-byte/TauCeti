/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-!
# The discrete triangle in the first Riesz sum

A second difference with unequal steps cancels the prefix exactly.
The two surviving sums are weighted by the distance to the respective
outer endpoint on each side, divided by the summation index.
-/

public section

open Finset

namespace TauCeti

/-- A second difference at three ordered cutoffs. The left and right steps
have ratio `t`, in the sense that `z - y = t * (y - x)`. No condition on the
coefficients or on the signs of the cutoffs is needed. -/
theorem rieszSum_triangle (a : ℕ → ℂ) {x y z t : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : z - y = t * (y - x)) :
    rieszSum a z - (1 + t : ℂ) * rieszSum a y + (t : ℂ) * rieszSum a x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * ((t * (n - x) / n : ℝ) : ℂ) +
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, a n * (((z - n) / n : ℝ) : ℂ) := by
  let F (u : ℝ) (n : ℕ) : ℂ := a n * ((u : ℂ) / n - 1)
  have he (u : ℝ) : rieszSum a u = ∑ n ∈ Ioc 0 ⌊u⌋₊, F u n := by
    have hi : Icc 1 ⌊u⌋₊ = Ioc 0 ⌊u⌋₊ := by ext; simp [Nat.succ_le_iff]
    rw [rieszSum_def, hi]
  have hz : z = y + t * (y - x) := by linarith
  have h₀ : ∑ n ∈ Ioc 0 ⌊x⌋₊, F z n - (1 + t : ℂ) * ∑ n ∈ Ioc 0 ⌊x⌋₊, F y n +
      (t : ℂ) * ∑ n ∈ Ioc 0 ⌊x⌋₊, F x n = 0 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun n _ ↦ ?_
    dsimp only [F]
    rw [hz]
    push_cast
    ring
  have h₁ : ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F z n - (1 + t : ℂ) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F y n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * ((t * (n - x) / n : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1).ne'
    dsimp only [F]
    rw [hz]
    push_cast
    field_simp
    ring
  have h₂ : ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, F z n =
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, a n * (((z - n) / n : ℝ) : ℂ) := by
    refine sum_congr rfl fun n hn ↦ ?_
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1).ne'
    dsimp only [F]
    push_cast
    field_simp
  rw [he, he, he, ← sum_Ioc_consecutive (F z) (Nat.zero_le _) (Nat.floor_mono hyz),
    ← sum_Ioc_consecutive (F z) (Nat.zero_le _) (Nat.floor_mono hxy),
    ← sum_Ioc_consecutive (F y) (Nat.zero_le _) (Nat.floor_mono hxy), ← h₂, ← h₁]
  linear_combination h₀

end TauCeti

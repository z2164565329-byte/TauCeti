/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Certificate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the integer certificate

The square of a linear form is nonnegative. The only approximation error
allowed by the checker is dominated by the reserved diagonal, by summing
the two-variable inequality obtained from the squares of x plus or minus y.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

variable {ι : Type*}

private theorem residual_pair {r d b : ℝ} (h : |r - d| ≤ b) (x y : ℝ) :
    x * y * d - (x ^ 2 * b / 2 + y ^ 2 * b / 2) ≤ x * y * r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (x + y)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x - y))]

private theorem diagonal_sum [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) (b : ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, x u * x v * (if u = v then (S.card : ℝ) * b else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (x u ^ 2 * b / 2 + x v ^ 2 * b / 2) := by
  let w := fun u ↦ x u ^ 2 * b / 2
  have he : (∑ _u ∈ S, ∑ v ∈ S, w v) = ∑ u ∈ S, ∑ _v ∈ S, w u := sum_comm
  simp only [sum_add_distrib]
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, hu, ↓reduceIte, sum_const, nsmul_eq_mul, w]
  ring

private theorem residual_nonneg [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    (R : ι → ι → ℝ) (b : ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ S, |R u v - (if u = v then (S.card : ℝ) * b else 0)| ≤ b) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, x u * x v * R u v := by
  have he := sum_le_sum (s := S) fun u hu ↦ sum_le_sum (s := S) fun v hv ↦
    residual_pair (h u hu v hv) (x u) (x v)
  simp only [sum_sub_distrib, diagonal_sum S x b, sub_self] at he
  exact he

private theorem factor_nonneg (S : Finset ι) (x : ι → ℝ) (L : ι → List ℤ) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, x u * x v * (columnProduct S.card (L u) (L v) : ℝ) := by
  let a (i : ℕ) (u : ι) := x u * ((L u).getD i 0 : ℝ)
  have he (u v : ι) :
      x u * x v * (columnProduct S.card (L u) (L v) : ℝ) =
        ∑ i ∈ range S.card, a i u * a i v := by
    simp only [columnProduct, Int.cast_sum, Int.cast_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ mul_mul_mul_comm _ _ _ _
  simp_rw [he, sum_comm (s := S) (t := range S.card)]
  refine sum_nonneg fun i _ ↦ ?_
  simp only [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

/-- A checked rational matrix inequality bounds the quotient for all real coefficients. -/
theorem GramCertificate.bound [DecidableEq ι] {S : Finset ι} {I J : ι → ι → ℚ}
    {q T B : ℚ} {L : ι → List ℤ} (h : GramCertificate S I J q T B L) (hT : 0 < T)
    (x : ι → ℝ) : realGram S J x ≤ (q : ℝ) * realGram S I x := by
  let R (u v : ι) := (T : ℝ) * ((q : ℝ) * I u v - J u v) - columnProduct S.card (L u) (L v)
  have hr (u : ι) (hu : u ∈ S) (v : ι) (hv : v ∈ S) :
      |R u v - (if u = v then (S.card : ℝ) * B else 0)| ≤ (B : ℝ) := by
    have hq := (Rat.cast_le (K := ℝ)).2 (h u hu v hv)
    unfold R
    push_cast at hq
    rw [apply_ite ((↑) : ℚ → ℝ)] at hq
    push_cast at hq
    exact hq
  have h₁ := residual_nonneg S x R B hr
  have h₂ := factor_nonneg S x L
  have he : (∑ u ∈ S, ∑ v ∈ S, x u * x v * R u v) =
      (T : ℝ) * ((q : ℝ) * realGram S I x - realGram S J x) -
        ∑ u ∈ S, ∑ v ∈ S, x u * x v * (columnProduct S.card (L u) (L v) : ℝ) := by
    simp only [realGram, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    unfold R
    ring
  rw [he] at h₁
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h₂.trans (sub_nonneg.mp h₁)) hT')

end TauCeti.SieveMaynard

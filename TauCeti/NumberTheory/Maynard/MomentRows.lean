/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Tables
public import TauCeti.NumberTheory.Maynard.Certificate

/-!
# Evaluating the two rational matrices at dimensions 104 and 105

Dimension 103 supplies the fibre moments for dimension 104. We recover the
missing row by deconvolving the row in dimension 104 by the row in dimension
one. The resulting table is checked up through degree ten.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

/-- A moment evaluated from a short table of power-sum coefficients. -/
def rowMoment (k : ℕ) (r : List ℚ) (a b : ℕ) : ℚ :=
  (a.factorial * b.factorial : ℚ) / (k + a + 2 * b).factorial * r.getD b 0

/-- Entries of the normalizing Gram matrix evaluated from row `r`. -/
def rowI (k : ℕ) (r : List ℚ) (u v : ℕ × ℕ) : ℚ :=
  rowMoment k r (u.1 + v.1) (u.2 + v.2)

/-- Entries of the sum of fibre Gram matrices evaluated from row `r`. -/
def rowJ (k : ℕ) (r : List ℚ) : ℕ × ℕ → ℕ × ℕ → ℚ :=
  maynardGramJWith k (rowMoment (k - 1) r)

/-- Composition coefficients for dimension 103 in degrees zero through ten. -/
def quadraticMomentRow103 : List ℚ :=
  [1, 206, 22248, 1679312, 99657856, 4960097664, 215725269888, 8436855709440,
   303122750388480, 10175989813327360, 323780646381424640]

private theorem checked_row103 :
    ∀ n < 11, (∑ i ∈ range n, quadraticMomentRow103.getD i 0 *
        (((2 * (n - i)).factorial : ℚ) / (n - i).factorial)) + quadraticMomentRow103.getD n 0 =
      quadraticMomentRow104.getD n 0 := by
  decide +kernel

/-- Recover the previous row by removing its convolution with the one-dimensional row. -/
theorem quadraticMomentCoeff_103 {n : ℕ} (hn : n < 11) :
    quadraticMomentCoeff 103 n = quadraticMomentRow103.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := quadraticMomentCoeff_104 hn
    rw [show 104 = 103 + 1 by rfl, quadraticMomentCoeff_add, sum_range_succ,
      Nat.sub_self, quadraticMomentCoeff_one, ← checked_row103 n hn] at h
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h
    have eq : (∑ i ∈ range n, quadraticMomentCoeff 103 i * quadraticMomentCoeff 1 (n - i)) =
        ∑ i ∈ range n, quadraticMomentRow103.getD i 0 *
          (((2 * (n - i)).factorial : ℚ) / (n - i).factorial) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      rw [ih i hi' (hi'.trans hn), quadraticMomentCoeff_one]
    rw [eq] at h
    exact add_left_cancel h

end TauCeti.SieveMaynard

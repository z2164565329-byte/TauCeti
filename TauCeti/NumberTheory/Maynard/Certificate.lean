/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# An integer certificate for a rational quadratic form

To prove a matrix is nonnegative, approximate a square root after subtracting
a small multiple of the identity. An entrywise bound on the remainder gives
an inequality valid for every real coefficient vector. The checker only
computes integer dot products and rational inequalities.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

variable {ι : Type*}

/-- Integer dot product, interpreting each list as a vector with trailing zeroes. -/
def columnProduct (n : ℕ) (u v : List ℤ) : ℤ :=
  ∑ i ∈ range n, u.getD i 0 * v.getD i 0

/-- The scaled difference has an approximate Gram factor with an error of at most
`B` in each entry after subtracting `#S * B` on the diagonal. -/
def GramCertificate [DecidableEq ι] (S : Finset ι) (I J : ι → ι → ℚ)
    (q T B : ℚ) (L : ι → List ℤ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, |T * (q * I u v - J u v) -
    columnProduct S.card (L u) (L v) - (if u = v then S.card * B else 0)| ≤ B

/-- A quadratic form with rational entries evaluated at a real vector. -/
noncomputable def realGram (S : Finset ι) (A : ι → ι → ℚ) (x : ι → ℝ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, x u * x v * (A u v : ℝ)

end TauCeti.SieveMaynard

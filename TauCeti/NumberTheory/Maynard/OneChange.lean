/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Tight
public import TauCeti.NumberTheory.Maynard.Swap

/-!
# Changing a single monomial suffices in dimension 104

The 42 functions chosen by Maynard for dimension 105 have optimal ratio
below four in dimension 104. Keeping 41 of them, replacing the constant by
(1-P₁)⁶ P₂⁴, and reoptimizing all 42 coefficients gives a quotient above
4.00043348215211. The two families have the same cardinality but different
maximum weighted degrees.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open Finset

private theorem swap_entries {u v : ℕ × ℕ} (hu : u ∈ maynardSwap) (hv : v ∈ maynardSwap) :
    maynardGramI 104 u v = rowI 104 quadraticMomentRow104 u v ∧
    maynardGramJ 104 u v = rowJ 104 quadraticMomentRow103 u v := by
  have bound : ∀ t ∈ maynardSwap, t.2 ≤ 5 := by decide +kernel
  have hu' := bound u hu
  have hv' := bound v hv
  constructor
  · rw [maynardGramI, simplexMoment_two, quadraticMomentCoeff_104 (by omega)]
    rfl
  unfold maynardGramJ rowJ maynardGramJWith
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp only
  rw [simplexMoment_two, show 104 - 1 = 103 from rfl, quadraticMomentCoeff_103 (by omega)]
  rfl

/-- The modified polynomial gives an admissible 104-dimensional test with a strict margin. -/
theorem maynardSwap_ratio :
    IsMaynardAdmissible 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) ∧
      (400043348215211 / 100000000000000 : ℝ) <
        maynardRatio 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) := by
  have ei : gramForm (maynardGramI 104) maynardSwap maynardSwapCoeffs =
      gramForm (rowI 104 quadraticMomentRow104) maynardSwap maynardSwapCoeffs := by
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    rw [(swap_entries hu hv).1]
  have ej : gramForm (maynardGramJ 104) maynardSwap maynardSwapCoeffs =
      gramForm (rowJ 104 quadraticMomentRow103) maynardSwap maynardSwapCoeffs := by
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    rw [(swap_entries hu hv).2]
  have hi := maynardSwap_pos
  have hj := maynardSwap_gt
  rw [← ei] at hi hj
  rw [← ej] at hj
  have hq : (0 : ℚ) < 400043348215211 / 100000000000000 := by decide +kernel
  have hj' := (mul_pos hq hi).trans hj
  refine ⟨isMaynardAdmissible_maynardPolynomial hi.ne' hj'.ne', ?_⟩
  rw [maynardRatio, sum_maynardJ_maynardPolynomial, maynardI_maynardPolynomial, ← Rat.cast_div]
  rw [show (400043348215211 / 100000000000000 : ℝ) =
      ((400043348215211 / 100000000000000 : ℚ) : ℝ) by norm_num]
  exact Rat.cast_lt.mpr ((lt_div_iff₀ hi).mpr hj)

/-- Same dimension, same number of terms. The original basis cannot pass four and the
modified basis admits a test that does. -/
theorem maynard_single_replacement :
    (maynardMonomials 11).card = 42 ∧ maynardSwap.card = 42 ∧
    maynardMonomials 11 \ maynardSwap = {(0, 0)} ∧
    maynardSwap \ maynardMonomials 11 = {(6, 4)} ∧
    (∀ a : ℕ × ℕ → ℝ, maynardRatio 104 (realMaynardPolynomial 104 11 a) < 4) ∧
    IsMaynardAdmissible 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) ∧
    4 < maynardRatio 104 (maynardPolynomial 104 maynardSwap maynardSwapCoeffs) := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := maynardSwap_support
  exact ⟨h₁, h₂, h₃, h₄, maynardRatio_104_lt_four, maynardSwap_ratio.1,
    lt_trans (by norm_num) maynardSwap_ratio.2⟩

/-- A lower bound for the full 104-dimensional variational problem. -/
theorem maynardM_104_gt :
    (400043348215211 / 100000000000000 : ℝ) < maynardM 104 :=
  maynardSwap_ratio.2.trans_le maynardSwap_ratio.1.ratio_le_maynardM

end TauCeti.SieveMaynard

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.ExtendedMoments

/-!
# Two replacements of weighted degree twelve suffice

Delete the constant and (1-P₁)³ P₂³. Insert (1-P₁)⁶ P₂³ and (1-P₁)⁴ P₂⁴.
All 42 integer coefficients below are nonzero. The result of these two
changes already exceeds four using weighted degree twelve.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

/-- The family obtained by the two replacements. -/
def replaceTwo : Finset (ℕ × ℕ) :=
  (maynardMonomials 11 \ {(0, 0), (3, 3)}) ∪ {(6, 3), (4, 4)}

/-- An integer vector for the two replacements. -/
def replaceTwoCoeffs : ℕ × ℕ → ℚ
  | (1, 0) => -22203416
  | (2, 0) => -24053898
  | (3, 0) => 40831715880
  | (4, 0) => -1620900332760
  | (5, 0) => 33118877002320
  | (6, 0) => -295925658819840
  | (7, 0) => 894526870446720
  | (8, 0) => -132623693556480
  | (9, 0) => 7938549719654400
  | (10, 0) => -71078150134252800
  | (11, 0) => 125294953690368000
  | (0, 1) => 851550
  | (1, 1) => 5068019112
  | (2, 1) => -33028618440
  | (3, 1) => -4723501524480
  | (4, 1) => 185552793533520
  | (5, 1) => -4032000000000000
  | (6, 1) => 34552320051553920
  | (7, 1) => -75950724298982400
  | (8, 1) => -214928630682796800
  | (9, 1) => 763359953332838400
  | (0, 2) => -191278680
  | (1, 2) => -449044149600
  | (2, 2) => 4723485369120
  | (3, 2) => 144469217168640
  | (4, 2) => -5396037716563200
  | (5, 2) => 150162321159244800
  | (6, 2) => -1295724156848352000
  | (7, 2) => 2882039288236416000
  | (0, 3) => 15947144640
  | (1, 3) => 19343559795840
  | (2, 3) => -205908317637120
  | (4, 3) => -26718299382297600
  | (5, 3) => -1335332265265152000
  | (0, 4) => -586382872320
  | (1, 4) => -408247990617600
  | (2, 4) => 2728796393030400
  | (3, 4) => -20783598729062400
  | (0, 5) => 8041638528000
  | (1, 5) => 3451811986022400
  | (6, 3) => 10458497336865177600
  | (4, 4) => 1436327127217382400
  | _ => 0

/-- The family keeps forty old terms and adds two, both of degree twelve. -/
theorem replaceTwo_support :
    replaceTwo.card = 42 ∧ replaceTwo ⊆ maynardMonomials 12 ∧
    maynardMonomials 11 \ replaceTwo = {(0, 0), (3, 3)} ∧
    replaceTwo \ maynardMonomials 11 = {(6, 3), (4, 4)} ∧
    ∀ u ∈ replaceTwo, replaceTwoCoeffs u ≠ 0 := by
  decide +kernel

/-- Its positive squared norm and the strict comparison giving a ratio above 4.00055. -/
theorem replaceTwo_forms :
    0 < gramForm (rowI 104 fullMomentRow104) replaceTwo replaceTwoCoeffs ∧
    80011 / 20000 * gramForm (rowI 104 fullMomentRow104) replaceTwo replaceTwoCoeffs <
      gramForm (rowJ 104 fullMomentRow103) replaceTwo replaceTwoCoeffs := by
  decide +kernel

end MaynardSwapCheck

end TauCeti.SieveMaynard

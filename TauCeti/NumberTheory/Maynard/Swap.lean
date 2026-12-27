/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.MomentRows

/-!
# A single change of basis monomials in Maynard's calculation

Keep 42 monomials, but replace 1 by (1-P₁)⁶ P₂⁴. This raises the maximum
weighted degree from eleven to fourteen. After reoptimizing the coefficients
the new ratio already exceeds four in dimension 104.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Section 8, equation (8.15) for the original family in dimension 105.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

/-- Drop the constant from Maynard's family and add one term of weighted degree fourteen. -/
def maynardSwap : Finset (ℕ × ℕ) :=
  insert (6, 4) ((maynardMonomials 11).erase (0, 0))

/-- A rational polynomial with integer coefficients on this new family. -/
def maynardSwapCoeffs : ℕ × ℕ → ℚ
  | (1, 0) => 36558953090
  | (2, 0) => -701021391162
  | (3, 0) => -23284174281792
  | (4, 0) => 1395844115821560
  | (5, 0) => -31360435455319200
  | (6, 0) => 274473144343868400
  | (7, 0) => -737711215368180480
  | (8, 0) => -627336048756977280
  | (9, 0) => -11487990546008928000
  | (10, 0) => 103225072343682643200
  | (11, 0) => -179924993796346444800
  | (0, 1) => -1682780754
  | (1, 1) => -7868109876120
  | (2, 1) => 141640064744640
  | (3, 1) => 3005478237749040
  | (4, 1) => -176508819782426880
  | (5, 1) => 4032000000000000000
  | (6, 1) => -32661560265893112960
  | (7, 1) => 65474153551370995200
  | (8, 1) => 347565844657408608000
  | (9, 1) => -1089469233732391142400
  | (0, 2) => 345145280640
  | (1, 2) => 663131025691200
  | (2, 2) => -10270684519996320
  | (3, 2) => -133111684148123520
  | (4, 2) => 6606444015184487040
  | (5, 2) => -159533085652829280000
  | (6, 2) => 1166015325208323744000
  | (7, 2) => -3328723565048620569600
  | (0, 3) => -26620043723280
  | (1, 3) => -27456944288578560
  | (2, 3) => 309894655689400320
  | (3, 3) => 3002379938897875200
  | (4, 3) => -53244211425539904000
  | (5, 3) => 1464058059941580364800
  | (0, 4) => 916952849245440
  | (1, 4) => 564655678243776000
  | (2, 4) => -3077633621041056000
  | (3, 4) => -55956538600744320000
  | (0, 5) => -11924336762553600
  | (1, 5) => -4739164044372172800
  | (6, 4) => -185160377251794776832000
  | _ => 0

/-- Exactly one term is deleted and one introduced, and every new coefficient is nonzero. -/
theorem maynardSwap_support :
    (maynardMonomials 11).card = 42 ∧ maynardSwap.card = 42 ∧
    maynardMonomials 11 \ maynardSwap = {(0, 0)} ∧
    maynardSwap \ maynardMonomials 11 = {(6, 4)} ∧
    ∀ u ∈ maynardSwap, maynardSwapCoeffs u ≠ 0 := by
  decide +kernel

/-- The tabulated normalizing form is positive. -/
theorem maynardSwap_pos :
    0 < gramForm (rowI 104 quadraticMomentRow104) maynardSwap maynardSwapCoeffs := by
  decide +kernel

/-- The new vector gives a quotient strictly greater than 4.00043348215211. -/
theorem maynardSwap_gt :
    400043348215211 / 100000000000000 *
      gramForm (rowI 104 quadraticMomentRow104) maynardSwap maynardSwapCoeffs <
    gramForm (rowJ 104 quadraticMomentRow103) maynardSwap maynardSwapCoeffs := by
  decide +kernel

end TauCeti.SieveMaynard

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.MomentRows

/-!
# Quadratic moments for monomials of weighted degree at most fourteen

A product of two such monomials can contain fourteen copies of the sum of
the squared coordinates. Verify the longer rows by convolution, then use
them to tabulate the entries of both forms for arbitrary subsets.
-/

public section

namespace TauCeti.SieveMaynard

open Finset

private def CorrectExtended (k : ℕ) (r : List ℚ) : Prop :=
  ∀ n < 15, quadraticMomentCoeff k n = r.getD n 0

private theorem CorrectExtended.add {k l : ℕ} {r s : List ℚ}
    (hr : CorrectExtended k r) (hs : CorrectExtended l s) (t : List ℚ)
    (h : ∀ n < 15, (∑ i ∈ range (n + 1), r.getD i 0 * s.getD (n - i) 0) = t.getD n 0) :
    CorrectExtended (k + l) t := by
  intro n hn
  rw [quadraticMomentCoeff_add, ← h n hn]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [hr i (by omega), hs (n - i) (by omega)]

private def coeffs1 : List ℚ :=
  [1, 2, 12, 120, 1680, 30240, 665280, 17297280, 518918400, 17643225600, 670442572800,
   28158588057600, 1295295050649600, 64764752532480000, 3497296636753920000]

private theorem correct1 : CorrectExtended 1 coeffs1 := by
  unfold CorrectExtended
  simp only [quadraticMomentCoeff_one]
  decide +kernel

private def coeffs2 : List ℚ :=
  [1, 4, 28, 288, 3984, 70080, 1506240, 38384640, 1133072640, 38038533120, 1431213235200,
   59645279232000, 2726781752217600, 135661078090137600, 7295806823277772800]

private theorem correct2 : CorrectExtended 2 coeffs2 :=
  correct1.add correct1 _ (by decide +kernel)

private def coeffs4 : List ℚ :=
  [1, 8, 72, 800, 11056, 188160, 3879168, 95038464, 2713810176, 88717178880, 3269209282560,
   134040035450880, 6049460947415040, 297878460111912960, 15885579857353113600]

private theorem correct4 : CorrectExtended 4 coeffs4 :=
  correct2.add correct2 _ (by decide +kernel)

private def coeffs8 : List ℚ :=
  [1, 16, 208, 2752, 40096, 668416, 13000960, 296928256, 7930127104, 244908122112, 8621923983360,
   341066088480768, 14967096674697216, 720801110980952064, 37758563274883203072]

private theorem correct8 : CorrectExtended 8 coeffs8 :=
  correct4.add correct4 _ (by decide +kernel)

private def coeffs12 : List ℚ :=
  [1, 24, 408, 6368, 100944, 1718784, 32626176, 707807232, 17778765312, 517644824576,
   17329450119168, 658420589248512, 27996893705396224, 1315497629444603904, 67580309407120883712]

private theorem correct12 : CorrectExtended 12 coeffs12 :=
  correct8.add correct4 _ (by decide +kernel)

private def coeffs13 : List ℚ :=
  [1, 26, 468, 7592, 123136, 2116608, 40115712, 862098432, 21359789568, 612942347264,
   20252713621504, 761242058403840, 32095889404493824, 1498197307593261056, 76569493252680450048]

private theorem correct13 : CorrectExtended 13 coeffs13 :=
  correct12.add correct1 _ (by decide +kernel)

private def coeffs26 : List ℚ :=
  [1, 52, 1612, 39520, 860080, 17742400, 363188800, 7661056000, 172398054400, 4273896140800,
   119820700979200, 3855795485900800, 142558859718246400, 5995959160043929600,
   282685032077968998400]

private theorem correct26 : CorrectExtended 26 coeffs26 :=
  correct13.add correct13 _ (by decide +kernel)

private def coeffs52 : List ℚ :=
  [1, 104, 5928, 246688, 8428784, 252345600, 6906315520, 178275968000, 4454563526400,
   110402644019200, 2785003398195200, 73644251270553600, 2110540522546892800,
   67753867719802880000, 2495008646546050252800]

private theorem correct52 : CorrectExtended 52 coeffs52 :=
  correct26.add correct26 _ (by decide +kernel)

/-- Composition coefficients for dimension `104`, in degrees zero through fourteen. -/
@[expose] def fullMomentRow104 : List ℚ :=
  [1, 208, 22672, 1726400, 103309856, 5182611200, 227087148288, 8943434732544, 323417467666176,
   10922337815633920, 349406131256565760, 10724133611951718400, 319792714333470310400,
   9393439503612349644800, 276418886588258769305600]

private theorem correct104 : CorrectExtended 104 fullMomentRow104 :=
  correct52.add correct52 _ (by decide +kernel)

/-- Composition coefficients in dimension 104 through degree fourteen. -/
theorem fullMomentCoeff_104 {n : ℕ} (hn : n < 15) :
    quadraticMomentCoeff 104 n = fullMomentRow104.getD n 0 :=
  correct104 n hn

/-- Composition coefficients for dimension 103 in degrees zero through fourteen. -/
@[expose] def fullMomentRow103 : List ℚ :=
  [1, 206, 22248, 1679312, 99657856, 4960097664, 215725269888, 8436855709440, 303122750388480,
   10175989813327360, 323780646381424640, 9890934375878369280, 293807313658356531200,
   8606257437560730419200, 252935287829227895193600]

private theorem checked_row103 :
    ∀ n < 15, (∑ i ∈ range n, fullMomentRow103.getD i 0 *
        (((2 * (n - i)).factorial : ℚ) / (n - i).factorial)) + fullMomentRow103.getD n 0 =
      fullMomentRow104.getD n 0 := by
  decide +kernel

/-- Recover the previous row by removing its convolution with the one-dimensional row. -/
theorem fullMomentCoeff_103 {n : ℕ} (hn : n < 15) :
    quadraticMomentCoeff 103 n = fullMomentRow103.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := fullMomentCoeff_104 hn
    rw [show 104 = 103 + 1 by rfl, quadraticMomentCoeff_add, sum_range_succ,
      Nat.sub_self, quadraticMomentCoeff_one, ← checked_row103 n hn] at h
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h
    have eq : (∑ i ∈ range n, quadraticMomentCoeff 103 i * quadraticMomentCoeff 1 (n - i)) =
        ∑ i ∈ range n, fullMomentRow103.getD i 0 *
          (((2 * (n - i)).factorial : ℚ) / (n - i).factorial) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      rw [ih i hi' (hi'.trans hn), quadraticMomentCoeff_one]
    rw [eq] at h
    exact add_left_cancel h

/-- The two forms in dimension 104 on all the monomials needed for the comparison. -/
theorem maynard_extended_entries {u v : ℕ × ℕ}
    (hu : u ∈ maynardMonomials 14) (hv : v ∈ maynardMonomials 14) :
    maynardGramI 104 u v = rowI 104 fullMomentRow104 u v ∧
    maynardGramJ 104 u v = rowJ 104 fullMomentRow103 u v := by
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  constructor
  · rw [maynardGramI, simplexMoment_two, fullMomentCoeff_104 (by omega)]
    rfl
  unfold maynardGramJ rowJ maynardGramJWith
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp only
  rw [simplexMoment_two, show 104 - 1 = 103 from rfl, fullMomentCoeff_103 (by omega)]
  rfl

end TauCeti.SieveMaynard

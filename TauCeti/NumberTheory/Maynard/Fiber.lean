/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integration of Maynard's polynomials along coordinate fibres

Expand the power of the sum of squares by the binomial theorem. Integrating
one coordinate at a time gives a beta integral and a new basis function on
the lower-dimensional simplex. We keep the unused mass to its full exponent,
including the extra one from each integration.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Lemma 8.2, equations (8.8)–(8.10).
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Finset

variable {k : ℕ}

/-- The remaining exponents after using the integration variable in `u.2 - c` factors. -/
def maynardFiberExponent (u : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (u.1 + 2 * (u.2 - c) + 1, c)

/-- Binomial coefficient times the beta factor of a fibre integral. -/
def maynardFiberCoeff (u : ℕ × ℕ) (c : ℕ) : ℚ :=
  u.2.choose c * ((u.1.factorial * (2 * (u.2 - c)).factorial : ℚ) /
    (u.1 + 2 * (u.2 - c) + 1).factorial)

/-- Polynomial on the remaining coordinates after integrating out one coordinate. -/
def maynardFiber (k : ℕ) (u : ℕ × ℕ) (t : Fin k → ℝ) : ℝ :=
  ∑ c ∈ range (u.2 + 1), (maynardFiberCoeff u c : ℝ) *
    maynardMonomial k (maynardFiberExponent u c) t

/-- The integrated polynomial is continuous on the remaining coordinate space. -/
theorem continuous_maynardFiber (u : ℕ × ℕ) : Continuous (maynardFiber k u) := by
  unfold maynardFiber maynardMonomial
  fun_prop

private theorem integral_beta {w : ℝ} (hw : 0 ≤ w) (b d : ℕ) :
    ∫ s in (0 : ℝ)..w, s ^ d * (w - s) ^ b =
      (b.factorial * d.factorial : ℝ) / (b + d + 1).factorial * w ^ (b + d + 1) := by
  rw [intervalIntegral.integral_of_le hw, integral_Ioc_eq_integral_Ioo]
  simpa only [sub_zero, Nat.add_comm d b, mul_comm (d.factorial : ℝ)] using
    Nat.integral_Ioo_sub_pow_mul_sub_pow d b hw

private theorem expand_maynardMonomial (m : Fin (k + 1)) (u : ℕ × ℕ) (t : Fin k → ℝ) (s : ℝ) :
    maynardMonomial (k + 1) u (m.insertNth s t) =
      ∑ c ∈ range (u.2 + 1), ((∑ i, t i ^ 2) ^ c * (u.2.choose c : ℝ)) *
        (s ^ (2 * (u.2 - c)) * (1 - ∑ i, t i - s) ^ u.1) := by
  have h : ∑ i, m.insertNth s t i ^ 2 = (∑ i, t i ^ 2) + s ^ 2 := by
    rw [Fin.sum_univ_succAbove _ m]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_comm (s ^ 2)]
  rw [maynardMonomial, Fin.sum_insertNth, h, add_pow, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← pow_mul, show 1 - (s + ∑ i, t i) = 1 - ∑ i, t i - s by ring]
  ring

/-- Equation (8.8) of Maynard, for an arbitrary choice of the coordinate. -/
theorem integral_maynardMonomial_insertNth (m : Fin (k + 1)) (u : ℕ × ℕ) {t : Fin k → ℝ}
    (ht : t ∈ coordinateSimplex (Fin k)) :
    (∫ s in (0 : ℝ)..(1 - ∑ i, t i), maynardMonomial (k + 1) u (m.insertNth s t)) =
      maynardFiber k u t := by
  have hw := sub_nonneg.mpr ((mem_coordinateSimplex _ _).mp ht).2
  simp_rw [expand_maynardMonomial]
  rw [intervalIntegral.integral_finsetSum, maynardFiber]
  · refine sum_congr rfl fun c _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_beta hw, maynardFiberCoeff,
      maynardMonomial, maynardFiberExponent]
    push_cast
    ring
  · intro c _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The fibre inner product multiplied by the number of coordinates is the second Gram entry. -/
theorem integral_maynardFiber_mul (k : ℕ) (u v : ℕ × ℕ) :
    ((k + 1 : ℕ) : ℝ) *
        (∫ t in coordinateSimplex (Fin k), maynardFiber k u t * maynardFiber k v t) =
      (maynardGramJ (k + 1) u v : ℝ) := by
  unfold maynardFiber maynardGramJ maynardGramJWith
  rw [integral_coordinateSimplex_sum_mul_sum _ _ _ _
    (fun i ↦ continuous_maynardMonomial (maynardFiberExponent u i))
    (fun i ↦ continuous_maynardMonomial (maynardFiberExponent v i))]
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  rw [integral_maynardMonomial_mul, maynardGramI, maynardFiberExponent, maynardFiberExponent,
    maynardFiberCoeff, maynardFiberCoeff]
  simp only [Rat.cast_mul, Rat.cast_natCast]
  ac_rfl

/-- The polynomial's contribution in each coordinate is the same lower-dimensional integral. -/
theorem maynardJ_maynardPolynomial (m : Fin (k + 1)) (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℚ) :
    maynardJ (k + 1) m (maynardPolynomial (k + 1) S a) =
      ∫ t in coordinateSimplex (Fin k), (∑ u ∈ S, (a u : ℝ) * maynardFiber k u t) ^ 2 := by
  rw [maynardPolynomial, maynardJ_indicator]
  refine setIntegral_congr_fun (isClosed_coordinateSimplex _).measurableSet fun t ht ↦ ?_
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_maynardMonomial_insertNth m _ ht]
  · intro u _
    apply Continuous.intervalIntegrable
    simp_rw [expand_maynardMonomial]
    fun_prop

/-- Maynard's Lemma 8.2 for the sum of the coordinate functionals. -/
theorem sum_maynardJ_maynardPolynomial (k : ℕ) (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℚ) :
    ∑ m, maynardJ k m (maynardPolynomial k S a) = (gramForm (maynardGramJ k) S a : ℝ) := by
  cases k with
  | zero => simp [gramForm, maynardGramJ, maynardGramJWith]
  | succ k =>
    simp_rw [maynardJ_maynardPolynomial, sq]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_coordinateSimplex_sum_mul_sum S S _ _ continuous_maynardFiber
        continuous_maynardFiber]
    simp only [gramForm, Rat.cast_sum, Rat.cast_mul, mul_sum]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm, integral_maynardFiber_mul]

end TauCeti.SieveMaynard

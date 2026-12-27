/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Gram
public import TauCeti.NumberTheory.Maynard.Radial
import TauCeti.Analysis.SpecialFunctions.Gamma.Dirichlet.PowerSum

/-!
# The first Gram identity for Maynard's variational problem

Multiplying two basis functions adds their exponents. The corresponding
inner product is therefore a single power-sum moment. Expanding the square
gives an identity for every finite rational coefficient vector.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Lemma 8.2, equation (8.7).
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Finset

/-- A basis function indexed by the exponents of the unused mass and the sum of squares. -/
def maynardMonomial (k : ℕ) (u : ℕ × ℕ) (t : Fin k → ℝ) : ℝ :=
  (1 - ∑ i, t i) ^ u.1 * (∑ i, t i ^ 2) ^ u.2

/-- Maynard's polynomial test function on the simplex, extended by zero. -/
def maynardPolynomial (k : ℕ) (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℚ) :
    (Fin k → ℝ) → ℝ :=
  (coordinateSimplex (Fin k)).indicator fun t ↦ ∑ u ∈ S, (a u : ℝ) * maynardMonomial k u t

variable {k : ℕ}

/-- Each basis function is continuous before extension by zero. -/
theorem continuous_maynardMonomial (u : ℕ × ℕ) : Continuous (maynardMonomial k u) := by
  unfold maynardMonomial
  fun_prop

/-- Expand the inner product of two finite linear combinations on the simplex. -/
theorem integral_coordinateSimplex_sum_mul_sum {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) {U : ι → (Fin k → ℝ) → ℝ} {V : κ → (Fin k → ℝ) → ℝ}
    (hU : ∀ u, Continuous (U u)) (hV : ∀ v, Continuous (V v)) :
    ∫ t in coordinateSimplex (Fin k),
        (∑ u ∈ S, a u * U u t) * (∑ v ∈ T, b v * V v t) =
      ∑ u ∈ S, ∑ v ∈ T, a u * b v * ∫ t in coordinateSimplex (Fin k), U u t * V v t := by
  let f (u : ι) (v : κ) (t : Fin k → ℝ) := a u * b v * (U u t * V v t)
  have hi (u : ι) (v : κ) : IntegrableOn (f u v) (coordinateSimplex (Fin k)) := by
    have hc : Continuous (f u v) :=
      continuous_const.mul ((hU u).mul (hV v))
    exact hc.continuousOn.integrableOn_compact (isCompact_coordinateSimplex _)
  have expand (t : Fin k → ℝ) :
      (∑ u ∈ S, a u * U u t) * (∑ v ∈ T, b v * V v t) =
        ∑ u ∈ S, ∑ v ∈ T, f u v t := by
    rw [sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ ↦ mul_mul_mul_comm _ _ _ _
  simp_rw [expand]
  rw [integral_finsetSum S fun u _ ↦ integrable_finsetSum T fun v _ ↦ hi u v]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum T fun v _ ↦ hi u v]
  exact sum_congr rfl fun v _ ↦ integral_const_mul _ _

/-- The inner product of two basis functions is a rational entry of the first Gram form. -/
theorem integral_maynardMonomial_mul (k : ℕ) (u v : ℕ × ℕ) :
    ∫ t in coordinateSimplex (Fin k), maynardMonomial k u t * maynardMonomial k v t =
      (maynardGramI k u v : ℝ) := by
  have h := integral_coordinateSimplex_weightedPowerSum (fun _ : Fin k ↦ 1)
    (u.1 + v.1) 2 (u.2 + v.2)
  simp only [one_mul, one_pow] at h
  unfold maynardGramI simplexMoment
  push_cast
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [maynardMonomial, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Maynard's Lemma 8.2 for the normalizing integral. -/
theorem maynardI_maynardPolynomial (k : ℕ) (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℚ) :
    maynardI k (maynardPolynomial k S a) = (gramForm (maynardGramI k) S a : ℝ) := by
  rw [maynardPolynomial, maynardI_indicator]
  simp_rw [sq]
  rw [integral_coordinateSimplex_sum_mul_sum S S _ _ continuous_maynardMonomial
    continuous_maynardMonomial]
  simp [gramForm, integral_maynardMonomial_mul]

end TauCeti.SieveMaynard

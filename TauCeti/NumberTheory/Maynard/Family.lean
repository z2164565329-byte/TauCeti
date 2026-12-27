/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.SharedColumns
public import TauCeti.NumberTheory.Maynard.LowerBound
public import TauCeti.NumberTheory.Maynard.RealPolynomial
public import TauCeti.NumberTheory.Maynard.Bounds

/-!
# Arbitrary real coefficients on a selected family of monomials

A missing term amounts to a zero coefficient. This lets us reuse the
integral identities in weighted degree fourteen for each smaller family,
and the same upper bound passes to every subset. For a lower bound it
is enough to exhibit rational coefficients.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

variable {S U : Finset (ℕ × ℕ)}

/-- The actual polynomial test with arbitrary real coefficients on a finite family. -/
def family (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) : (Fin 104 → ℝ) → ℝ :=
  (coordinateSimplex (Fin 104)).indicator fun t ↦ ∑ u ∈ S, x u * maynardMonomial 104 u t

/-- Some real coefficient vector on the family crosses the strict threshold. -/
def Crosses (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ x : ℕ × ℕ → ℝ, 4 < maynardRatio 104 (family S x)

private def restrict (S : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) (u : ℕ × ℕ) : ℝ :=
  if u ∈ S then x u else 0

private theorem family_extend (hs : S ⊆ U) (x : ℕ × ℕ → ℝ) :
    family S x = family U (restrict S x) := by
  have h (t : Fin 104 → ℝ) :
      ∑ u ∈ S, x u * maynardMonomial 104 u t =
      ∑ u ∈ U, restrict S x u * maynardMonomial 104 u t := by
    rw [← sum_subset hs (f := fun u ↦ restrict S x u * maynardMonomial 104 u t)
      (fun u _ hu ↦ by simp [restrict, hu])]
    exact sum_congr rfl fun u hu ↦ by simp [restrict, hu]
  unfold family
  simp_rw [h]

/-- Each polynomial on a subfamily can be represented on the larger family. -/
theorem exists_family_eq_of_subset (hs : S ⊆ U) (x : ℕ × ℕ → ℝ) :
    ∃ y, family S x = family U y :=
  ⟨_, family_extend hs x⟩

/-- Allowing more monomials keeps each existing successful test. -/
theorem Crosses.mono (h : Crosses S) (hs : S ⊆ U) : Crosses U := by
  obtain ⟨x, hx⟩ := h
  rw [family_extend hs] at hx
  exact ⟨_, hx⟩

private theorem gram_extend (hs : S ⊆ U) (A : ℕ × ℕ → ℕ × ℕ → ℚ) (x : ℕ × ℕ → ℝ) :
    realGram U A (restrict S x) = realGram S A x := by
  unfold realGram
  symm
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun u hu ↦ ?_
    refine Eq.trans ?_ (sum_subset hs ?_)
    · exact sum_congr rfl fun v hv ↦ by simp [restrict, hu, hv]
    · intro v _ hv
      simp [restrict, hv]
  · intro u _ hu
    simp [restrict, hu]

/-- A certificate on the rational entries excludes every real vector. -/
theorem family_le_cutoff (hS : S ⊆ maynardMonomials 14)
    (hc : ∃ L, GramCertificate S (rowI 104 fullMomentRow104)
      (rowJ 104 fullMomentRow103) cutoff scale tolerance L) (x : ℕ × ℕ → ℝ) :
    maynardRatio 104 (family S x) ≤ (cutoff : ℝ) := by
  obtain ⟨L, hL⟩ := hc
  have h : GramCertificate S (maynardGramI 104) (maynardGramJ 104) cutoff scale tolerance L := by
    intro u hu v hv
    obtain ⟨ei, ej⟩ := maynard_extended_entries (hS hu) (hS hv)
    rw [ei, ej]
    exact hL u hu v hv
  have hi : 0 ≤ maynardI 104 (family S x) :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rcases hi.eq_or_lt with he | hp
  · rw [maynardRatio, ← he, div_zero]
    exact_mod_cast (by decide +kernel : 0 ≤ cutoff)
  rw [maynardRatio, div_le_iff₀ hp, family_extend hS]
  change (∑ m, maynardJ 104 m (realMaynardPolynomial 104 14 (restrict S x))) ≤
    (cutoff : ℝ) * maynardI 104 (realMaynardPolynomial 104 14 (restrict S x))
  rw [sum_maynardJ_realMaynardPolynomial, maynardI_realMaynardPolynomial,
    gram_extend hS, gram_extend hS]
  exact h.bound (by decide +kernel) x

/-- A strict upper bound covering each real coefficient vector rules out a crossing. -/
theorem not_crosses (hS : S ⊆ maynardMonomials 14)
    (hc : ∃ L, GramCertificate S (rowI 104 fullMomentRow104)
      (rowJ 104 fullMomentRow103) cutoff scale tolerance L) : ¬Crosses S := by
  rintro ⟨x, hx⟩
  have hq : (cutoff : ℝ) < 4 := by exact_mod_cast (by decide +kernel : cutoff < 4)
  exact (family_le_cutoff hS hc x).not_gt (hq.trans hx)

/-- Exact rational inequalities give a successful polynomial in the real family. -/
theorem crosses_of_gram (hS : S ⊆ maynardMonomials 14) (x : ℕ × ℕ → ℚ)
    (hi : 0 < gramForm (rowI 104 fullMomentRow104) S x)
    (hj : 4 * gramForm (rowI 104 fullMomentRow104) S x <
      gramForm (rowJ 104 fullMomentRow103) S x) : Crosses S := by
  have ei : gramForm (maynardGramI 104) S x = gramForm (rowI 104 fullMomentRow104) S x := by
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    rw [(maynard_extended_entries (hS hu) (hS hv)).1]
  have ej : gramForm (maynardGramJ 104) S x = gramForm (rowJ 104 fullMomentRow103) S x := by
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    rw [(maynard_extended_entries (hS hu) (hS hv)).2]
  rw [← ei] at hi hj
  rw [← ej] at hj
  refine ⟨fun u ↦ (x u : ℝ), ?_⟩
  change 4 < maynardRatio 104 (maynardPolynomial 104 S x)
  rw [maynardRatio, sum_maynardJ_maynardPolynomial, maynardI_maynardPolynomial, ← Rat.cast_div]
  exact_mod_cast (lt_div_iff₀ hi).mpr hj

end MaynardSwapCheck

end TauCeti.SieveMaynard

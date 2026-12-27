/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.MomentRows
public import TauCeti.NumberTheory.Maynard.RealPolynomial
public import TauCeti.NumberTheory.Maynard.LowerBound
import TauCeti.NumberTheory.Maynard.Bounds

/-!
# From tabulated entries to the optimum over all real coefficients

The lower endpoint needs just one test function, with positive squared norm.
For the upper endpoint we use the Gram certificate on the whole vector space
of coefficients. The admissible functions for the unrestricted variational
problem also include each of the rational lower witnesses.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open Finset

variable {k D : ℕ} {r s : List ℚ}

/-- A table of the coefficients needed for weighted degrees at most eleven. -/
def IsMomentRow (k : ℕ) (r : List ℚ) : Prop :=
  ∀ {n : ℕ}, n < 11 → quadraticMomentCoeff k n = r.getD n 0

/-- On the specified monomials the first entries agree with the table. -/
theorem IsMomentRow.entryI (hr : IsMomentRow k r) (hD : D ≤ 11)
    {u v : ℕ × ℕ} (hu : u ∈ maynardMonomials D) (hv : v ∈ maynardMonomials D) :
    maynardGramI k u v = rowI k r u v := by
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  rw [maynardGramI, simplexMoment_two, hr (by omega)]
  rfl

/-- The second entries are computed on the simplex of dimension one less. -/
theorem IsMomentRow.entryJ (hs : IsMomentRow (k - 1) s) (hD : D ≤ 11)
    {u v : ℕ × ℕ} (hu : u ∈ maynardMonomials D) (hv : v ∈ maynardMonomials D) :
    maynardGramJ k u v = rowJ k s u v := by
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  unfold maynardGramJ rowJ maynardGramJWith
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp only
  rw [simplexMoment_two, hs (by omega)]
  rfl

private theorem gram_eq_of_entries {S : Finset (ℕ × ℕ)} (a : ℕ × ℕ → ℚ)
    {A B : ℕ × ℕ → ℕ × ℕ → ℚ} (h : ∀ u ∈ S, ∀ v ∈ S, A u v = B u v) :
    gramForm A S a = gramForm B S a := by
  exact sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦
    congrArg (a u * a v * ·) (h u hu v hv)

/-- Every real choice of the coefficients satisfies this upper bound. -/
theorem maynardPolynomial_upper (hD : D ≤ 11) (hr : IsMomentRow k r) (hs : IsMomentRow (k - 1) s)
    {q T B : ℚ} {L : ℕ × ℕ → List ℤ} (hT : 0 < T)
    (hc : GramCertificate (maynardMonomials D) (rowI k r) (rowJ k s) q T B L) :
    ∀ v ∈ maynardPolynomialRatios k D, v ≤ (q : ℝ) := by
  rintro _ ⟨x, hp, rfl⟩
  have h : GramCertificate (maynardMonomials D) (maynardGramI k) (maynardGramJ k) q T B L := by
    intro u hu v hv
    rw [hr.entryI hD hu hv, hs.entryJ hD hu hv]
    exact hc u hu v hv
  rw [maynardRatio, div_le_iff₀ hp, sum_maynardJ_realMaynardPolynomial,
    maynardI_realMaynardPolynomial]
  exact h.bound hT x

/-- The same rational polynomial gives a lower bound for the unrestricted supremum. -/
theorem maynardPolynomial_lower (hD : D ≤ 11) (hr : IsMomentRow k r) (hs : IsMomentRow (k - 1) s)
    {p : ℚ} {a : ℕ × ℕ → ℚ} (hp : 0 < p)
    (hi : 0 < gramForm (rowI k r) (maynardMonomials D) a)
    (hj : p * gramForm (rowI k r) (maynardMonomials D) a <
      gramForm (rowJ k s) (maynardMonomials D) a) :
    (∃ v ∈ maynardPolynomialRatios k D, (p : ℝ) < v) ∧ (p : ℝ) < maynardM k := by
  have ei := gram_eq_of_entries (S := maynardMonomials D) a fun _ hu _ hv ↦ hr.entryI hD hu hv
  have ej := gram_eq_of_entries (S := maynardMonomials D) a fun _ hu _ hv ↦ hs.entryJ hD hu hv
  rw [← ei] at hi hj
  rw [← ej] at hj
  have hj' := (mul_pos hp hi).trans hj
  have hq := (Rat.cast_lt (K := ℝ)).mpr ((lt_div_iff₀ hi).mpr hj)
  refine ⟨?_, hq.trans_le (maynardGram_ratio_le_maynardM hi.ne' hj'.ne')⟩
  refine ⟨_, ⟨fun u ↦ (a u : ℝ), ?_, rfl⟩, ?_⟩
  · rw [maynardI_realMaynardPolynomial, realGram_cast]
    exact_mod_cast hi
  · rw [maynardRatio, sum_maynardJ_realMaynardPolynomial, maynardI_realMaynardPolynomial,
      realGram_cast, realGram_cast, ← Rat.cast_div]
    exact hq

/-- Enclose the restricted problem from both sides, and retain its lower bound for `maynardM`. -/
theorem maynardPolynomial_enclosure (hD : D ≤ 11) (hr : IsMomentRow k r)
    (hs : IsMomentRow (k - 1) s) {p q T B : ℚ} {a : ℕ × ℕ → ℚ} (hp : 0 < p) (hT : 0 < T)
    (hi : 0 < gramForm (rowI k r) (maynardMonomials D) a)
    (hj : p * gramForm (rowI k r) (maynardMonomials D) a <
      gramForm (rowJ k s) (maynardMonomials D) a)
    (hc : ∃ L, GramCertificate (maynardMonomials D) (rowI k r) (rowJ k s) q T B L) :
    (p : ℝ) < maynardPolynomialSup k D ∧ maynardPolynomialSup k D ≤ (q : ℝ) ∧
      (p : ℝ) < maynardM k := by
  obtain ⟨L, hL⟩ := hc
  obtain ⟨⟨v, hv, hlt⟩, hM⟩ := maynardPolynomial_lower hD hr hs hp hi hj
  have hu := maynardPolynomial_upper hD hr hs hT hL
  exact ⟨hlt.trans_le (le_csSup ⟨q, fun _ hx ↦ hu _ hx⟩ hv),
    csSup_le ⟨v, hv⟩ (fun _ hx ↦ hu _ hx), hM⟩

/-- An actual polynomial with positive energy is bounded by the restricted supremum. -/
theorem maynardRatio_le_polynomialSup (a : ℕ × ℕ → ℝ)
    (h : 0 < maynardI k (realMaynardPolynomial k D a)) :
    maynardRatio k (realMaynardPolynomial k D a) ≤ maynardPolynomialSup k D := by
  refine le_csSup ?_ ⟨a, h, rfl⟩
  refine ⟨k, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact maynardRatio_le _

end TauCeti.SieveMaynard

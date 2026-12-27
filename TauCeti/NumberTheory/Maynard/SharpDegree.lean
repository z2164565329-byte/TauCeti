/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Family
public import TauCeti.NumberTheory.Maynard.Rejected
public import TauCeti.NumberTheory.Maynard.NewWitness
public import TauCeti.NumberTheory.Maynard.OneChange

/-!
# The exact tradeoff between weighted degree and replacements in dimension 104

Start with Maynard's forty-two monomials, keep forty-two slots, and allow arbitrary
real coefficients. If the highest allowed weighted degree is twelve or thirteen,
two replacements are necessary and sufficient to exceed four. From fourteen
onward one replacement suffices. At degree eleven or lower no choice works.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

/-- Increasing the weighted degree keeps all the old monomials. -/
theorem monomials_mono {d e : ℕ} (h : d ≤ e) : maynardMonomials d ⊆ maynardMonomials e := by
  intro t ht
  simp only [maynardMonomials, mem_filter, mem_product, mem_range] at ht ⊢
  omega

/-- No real vector on the original monomials can cross the threshold. -/
theorem not_crosses_original : ¬Crosses (maynardMonomials 11) := by
  rintro ⟨x, hx⟩
  exact (maynardRatio_104_lt_four x).not_ge hx.le

/-- Except for two degree-fourteen terms, even a forty-third term cannot suffice. -/
theorem not_crosses_insert {b : ℕ × ℕ} (hb : b ∈ additions \ candidates) :
    ¬Crosses (insert b (maynardMonomials 11)) := by
  apply not_crosses _ (extra_certificate hb)
  exact insert_subset (mem_sdiff.mp (mem_sdiff.mp hb).1).1 (monomials_mono (by decide))

/-- Any successful family must introduce a new term, regardless of its size. -/
theorem Crosses.new_term {S : Finset (ℕ × ℕ)} (h : Crosses S) :
    ∃ b ∈ S, b ∉ maynardMonomials 11 :=
  not_subset.mp fun hs ↦ not_crosses_original (h.mono hs)

/-- One new term up through degree thirteen still cannot suffice. -/
theorem not_crosses_of_one_new {S : Finset (ℕ × ℕ)} (hs : S ⊆ maynardMonomials 13)
    (hc : (S \ maynardMonomials 11).card ≤ 1) : ¬Crosses S := by
  intro h
  obtain ⟨b, hb, hn⟩ := h.new_term
  have he : maynardMonomials 13 \ maynardMonomials 11 ⊆ additions \ candidates := by
    decide +kernel
  apply not_crosses_insert (he (mem_sdiff.mpr ⟨hs hb, hn⟩))
  apply h.mono
  intro u hu
  by_cases h₀ : u ∈ maynardMonomials 11
  · exact mem_insert_of_mem h₀
  exact mem_insert.mpr (.inl (card_le_one_iff.mp hc
    (mem_sdiff.mpr ⟨hu, h₀⟩) (mem_sdiff.mpr ⟨hb, hn⟩)))

/-- Two degree-twelve terms in place of two old ones suffice. -/
theorem crosses_replaceTwo : Crosses replaceTwo := by
  obtain ⟨hi, hj⟩ := replaceTwo_forms
  refine crosses_of_gram (replaceTwo_support.2.1.trans (monomials_mono (by decide)))
    replaceTwoCoeffs hi ?_
  exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) hi) hj

/-- Replacing the constant by the term indexed by (6,4) suffices. -/
theorem crosses_maynardSwap : Crosses maynardSwap := by
  refine ⟨fun u ↦ (maynardSwapCoeffs u : ℝ), ?_⟩
  exact maynard_single_replacement.2.2.2.2.2.2

/-- Among the monomials of weighted degree at most d, can one choose 42,
at most r of them new, with some real coefficients giving a quotient above 4? -/
def Feasible (d r : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S.card = 42 ∧ S ⊆ maynardMonomials d ∧
    (S \ maynardMonomials 11).card ≤ r ∧ Crosses S

end MaynardSwapCheck

open MaynardSwapCheck

/-- **Exact classification in dimension 104.** For a family of 42 monomials, exceeding
four requires either degree at least 14 with at least one replacement available,
or degree at least 12 with at least two replacements available. Both suffice. -/
theorem maynard_104_degree_replacements (d r : ℕ) :
    Feasible d r ↔ (14 ≤ d ∧ 1 ≤ r) ∨ (12 ≤ d ∧ 2 ≤ r) := by
  constructor
  · rintro ⟨S, _, hS, hc, h⟩
    obtain ⟨b, hb, hn⟩ := h.new_term
    have hd : 12 ≤ d := by
      by_contra! hlt
      exact hn (monomials_mono (by omega : d ≤ 11) (hS hb))
    have hr : 0 < r := lt_of_lt_of_le
      (card_pos.mpr ⟨b, mem_sdiff.mpr ⟨hb, hn⟩⟩) hc
    by_cases h₁ : 14 ≤ d
    · exact .inl ⟨h₁, hr⟩
    refine .inr ⟨hd, ?_⟩
    by_contra! h₂
    exact not_crosses_of_one_new (hS.trans (monomials_mono (by omega))) (by omega) h
  · rintro (⟨hd, hr⟩ | ⟨hd, hr⟩)
    · refine ⟨maynardSwap, maynardSwap_support.2.1, ?_, ?_, crosses_maynardSwap⟩
      · exact Subset.trans (by decide +kernel : maynardSwap ⊆ maynardMonomials 14)
          (monomials_mono hd)
      · rw [maynardSwap_support.2.2.2.1, card_singleton]
        exact hr
    · exact ⟨replaceTwo, replaceTwo_support.1, replaceTwo_support.2.1.trans (monomials_mono hd),
        le_trans (by decide +kernel : (replaceTwo \ maynardMonomials 11).card ≤ 2) hr,
        crosses_replaceTwo⟩

end TauCeti.SieveMaynard

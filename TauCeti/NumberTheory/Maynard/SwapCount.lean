/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.SharpDegree
public import TauCeti.NumberTheory.Maynard.WinA
public import TauCeti.NumberTheory.Maynard.WinB

/-!
# Classification of all 924 single replacements at weighted degree fourteen

A choice consists of the discarded old monomial and the new monomial.
The success condition concerns the original integrals for arbitrary real
coefficients. For exactly 46 choices a quotient above four is possible.
For every other choice the quotient is at most 3.99999999.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

/-- All single replacements up to weighted degree fourteen, deletion first. -/
def options := maynardMonomials 11 ×ˢ additions

/-- A finite list of the successful replacements. -/
def winners : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (validA ×ˢ {(6, 4)}) ∪ (validB ×ˢ {(4, 5)})

/-- Each listed replacement admits a quotient strictly larger than four. -/
theorem crosses_of_mem_winners {a b : ℕ × ℕ} (h : (a, b) ∈ winners) :
    Crosses (replaceOne a b) := by
  simp only [winners, mem_union, mem_product, mem_singleton] at h
  rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact crosses_validA ha
  · exact crosses_validB ha

/-- The other choices are uniformly separated from the threshold, even when all
coefficients may be chosen freely in the reals. -/
theorem ratio_le_of_notMem_winners {a b : ℕ × ℕ} (h : (a, b) ∈ options)
    (hw : (a, b) ∉ winners) (x : ℕ × ℕ → ℝ) :
    maynardRatio 104 (family (replaceOne a b) x) ≤ (cutoff : ℝ) := by
  obtain ⟨ha, hb⟩ := mem_product.mp h
  have hU : insert b (maynardMonomials 11) ⊆ maynardMonomials 14 :=
    insert_subset (mem_sdiff.mp hb).1 (monomials_mono (by decide))
  have hS : replaceOne a b ⊆ insert b (maynardMonomials 11) :=
    insert_subset_insert _ (erase_subset _ _)
  by_cases hc : b ∈ candidates
  · have cover : ∀ u ∈ maynardMonomials 11, ∀ v ∈ candidates,
        (u, v) ∈ winners ∨ (u, v) ∈ blocked := by
      decide +kernel
    exact family_le_cutoff (hS.trans hU) (border_certificate ((cover a ha b hc).resolve_left hw)) x
  obtain ⟨y, hy⟩ := exists_family_eq_of_subset hS x
  rw [hy]
  exact family_le_cutoff hU (extra_certificate (mem_sdiff.mpr ⟨hb, hc⟩)) y

end MaynardSwapCheck

open MaynardSwapCheck

/-- **Complete classification of single replacements in dimension 104.** The two
explicit finite lists characterize success with arbitrary real coefficients. -/
theorem maynard_104_single_replacement_iff {a b : ℕ × ℕ} (h : (a, b) ∈ options) :
    Crosses (replaceOne a b) ↔ (a, b) ∈ winners := by
  refine ⟨?_, crosses_of_mem_winners⟩
  rintro ⟨x, hx⟩
  by_contra hw
  have ht : (cutoff : ℝ) < 4 := by exact_mod_cast (by decide +kernel : cutoff < 4)
  exact (ratio_le_of_notMem_winners h hw x).not_gt (ht.trans hx)

open Classical in
/-- Of 924 single replacements, exactly 46 succeed and 878 cannot exceed four.
The successful deletions split into 28 and 18 according to the new term. -/
theorem maynard_104_single_replacement_count :
    options.card = 924 ∧
    (options.filter fun p ↦ Crosses (replaceOne p.1 p.2)).card = 46 ∧
    (options.filter fun p ↦ ¬Crosses (replaceOne p.1 p.2)).card = 878 ∧
    validA.card = 28 ∧ validB.card = 18 := by
  have sub : winners ⊆ options := by decide +kernel
  have he : (options.filter fun p ↦ Crosses (replaceOne p.1 p.2)) = winners := by
    ext ⟨a, b⟩
    rw [mem_filter]
    exact ⟨fun h ↦ (maynard_104_single_replacement_iff h.1).mp h.2,
      fun h ↦ ⟨sub h, (maynard_104_single_replacement_iff (sub h)).mpr h⟩⟩
  have hn : (options.filter fun p ↦ ¬Crosses (replaceOne p.1 p.2)) = options \ winners := by
    ext ⟨a, b⟩
    rw [mem_filter, mem_sdiff]
    exact and_congr_right fun h ↦ not_congr (maynard_104_single_replacement_iff h)
  rw [he, hn, card_sdiff_of_subset sub]
  decide +kernel

end TauCeti.SieveMaynard

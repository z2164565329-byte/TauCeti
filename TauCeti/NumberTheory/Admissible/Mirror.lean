/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Admissible.Optimal
import Mathlib.Combinatorics.Colex

/-!
# Counting narrow admissible configurations up to reflection

The two mirror images of a nonsymmetric pattern have the same span.
Choose the image with smaller binary encoding as the unique representative.
-/

public section

namespace TauCeti.SieveMaynard.Diameter

open Finset

/-- An admissible triple has diameter at least six. The two normalized
patterns are `{0, 2, 6}` and `{0, 4, 6}`. -/
theorem three : Classification 3 6 2 := by
  have he : patterns 3 6 = ((range 7).powerset.filter fun H ↦ IsAdmissible H ∧ 3 ≤ #H) := by
    ext H
    rw [mem_patterns, mem_filter, mem_powerset]
  refine ⟨?_, by rw [he]; decide +kernel, by rw [he]; decide +kernel⟩
  intro H ha hc
  have hp := card_pos.mp (by omega : 0 < #H)
  let a := H.min' hp
  let G := H.image (· - a)
  have he : G.image (· + a) = H := by
    rw [show G = H.image (· - a) from rfl, image_image]
    exact (image_congr (g := fun x ↦ x)
      (fun x hx ↦ Nat.sub_add_cancel (min'_le _ x hx))).trans image_id'
  have hG := (isAdmissible_image_add_right_iff (H := G) a).mp (he.symm ▸ ha)
  have hg : 3 ≤ #G := hc.trans (he ▸ card_image_le (s := G) (f := (· + a)))
  refine ⟨a, min'_mem _ _, ?_⟩
  by_contra! h
  have hb : G ⊆ range 6 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := h y hy
    exact mem_range.mpr (by omega)
  have ht : ∀ s ∈ (range 6).powerset, IsAdmissible s → #s < 3 := by decide +kernel
  exact (ht G (mem_powerset.mpr hb) hG).not_ge hg

/-- Reflection in the midpoint of `[0,d]`. -/
def mirror (d : ℕ) (H : Finset ℕ) := H.image (d - ·)

private theorem twice {d : ℕ} {H : Finset ℕ} (hb : H ⊆ range (d + 1)) :
    mirror d (mirror d H) = H := by
  unfold mirror
  rw [image_image]
  refine (image_congr (g := fun x ↦ x) ?_).trans image_id'
  intro x hx
  have := mem_range.mp (hb hx)
  dsimp
  omega

/-- Admissibility is preserved by reflection inside a containing interval. -/
theorem mirror_mem {d k : ℕ} {H : Finset ℕ} (hh : H ∈ patterns k d) :
    mirror d H ∈ patterns k d := by
  obtain ⟨hb, ha, hc⟩ := mem_patterns.mp hh
  refine mem_patterns.mpr ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by omega)
  · rw [isAdmissible_def]
    intro p hp
    obtain ⟨a, h⟩ := (isAdmissible_def _).mp ha p hp
    let b := d + (p - a % p)
    have ha' : a + b ≡ d [MOD p] := by
      calc
        _ ≡ a % p + b [MOD p] := (Nat.mod_modEq a p).symm.add_right b
        _ = d + p := by
          have := Nat.mod_lt a hp.pos
          unfold b
          omega
        _ ≡ d [MOD p] := Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    refine ⟨b, fun y hy hm ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hd : x ≤ d := Nat.le_of_lt_succ (mem_range.mp (hb hx))
    have ht := hm.add_left x
    rw [Nat.add_sub_of_le hd] at ht
    exact h x hx (Nat.ModEq.add_right_cancel' b (ht.symm.trans ha'.symm))
  · have he : #(mirror d (mirror d H)) ≤ #(mirror d H) := card_image_le
    rw [twice hb] at he
    exact hc.trans he

private def code (H : Finset ℕ) := ∑ i ∈ H, (2 : ℕ) ^ i

private theorem code_injective : Function.Injective code := by
  intro H G he
  have h := congrArg (fun n : ℕ ↦ n.bitIndices.toFinset) he
  simpa only [code, Finset.toFinset_bitIndices_sum_two_pow] using h

/-- Select the member of each reflection pair with smaller binary code. -/
def representatives (k d : ℕ) : Finset (Finset ℕ) :=
  (patterns k d).filter fun H ↦ code H < code (mirror d H)

/-- A configuration and its reflection give exactly one representative. -/
theorem Classification.representatives_card {k d c : ℕ} (h : Classification k d c) :
    2 * #(representatives k d) = c := by
  let A := patterns k d
  let R := representatives k d
  let Q := A.filter fun H ↦ ¬ code H < code (mirror d H)
  have invol {H : Finset ℕ} (hh : H ∈ A) := twice (mem_patterns.mp hh).1
  have eq : #R = #Q := by
    apply card_bij' (fun H _ ↦ mirror d H) (fun H _ ↦ mirror d H)
    · intro H hh
      obtain ⟨ha, hl⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mirror_mem ha, by rw [invol ha]; exact not_lt.mpr hl.le⟩
    · intro H hh
      obtain ⟨ha, hl⟩ := mem_filter.mp hh
      have he : code (mirror d H) ≠ code H :=
        fun e ↦ (h.extremal H ha).2.2.2 (code_injective e.symm)
      refine mem_filter.mpr ⟨mirror_mem ha, ?_⟩
      rw [invol ha]
      exact lt_of_le_of_ne (not_lt.mp hl) he
    · exact fun _ hh ↦ invol (mem_filter.mp hh).1
    · exact fun _ hh ↦ invol (mem_filter.mp hh).1
  have hh : #R + #Q = #A := card_filter_add_card_filter_not _
  rw [← eq, ← two_mul] at hh
  exact hh.trans h.count

end TauCeti.SieveMaynard.Diameter

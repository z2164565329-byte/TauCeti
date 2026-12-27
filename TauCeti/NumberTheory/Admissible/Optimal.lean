/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Admissible.Tuples
import Mathlib.Combinatorics.Colex

/-!
# Sharp admissible diameters for 50, 51 and 54 shifts

Use one bit per position, spaced ten bits apart. Reduction modulo
1023 counts its elements as long as the interval contains fewer than 1023 integers.
At each prime, try every possible missing nonzero residue. Intersect the available
positions with the corresponding mask and prune every node below the target size.

The problem and the extremal examples are discussed by D. H. J. Polymath,
*Variants of the Selberg sieve, and bounded intervals containing many primes*,
Theorem 3.3 and §10.1. The finite checks here are performed by Lean's kernel.
-/

public section

namespace TauCeti.SieveMaynard.Diameter

open Finset

private def bits (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ (10 * i)

private def row (d p : ℕ) : List ℕ :=
  (List.range (p - 1)).map fun r ↦ bits ((range d).filter fun i ↦ i % p ≠ r + 1)

private def selectRows (k : ℕ) : List (List ℕ) → ℕ → List ℕ
  | [], x => [x]
  | m :: ms, x => m.flatMap fun b ↦
    if k ≤ (x &&& b) % 1023 then selectRows k ms (x &&& b) else []

private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def decode (n x : ℕ) : Finset ℕ :=
  (range n).filter fun i ↦ x.testBit (10 * i)

private def candidates (k d : ℕ) : Finset (Finset ℕ) :=
  ((selectRows k (primes.map (row (d + 1))) (bits (range (d + 1)))).map
    (decode (d + 1))).toFinset

private def cert (k d c : ℕ) : Bool :=
  let C := candidates k d
  let A := C.filter IsAdmissible
  decide ((∀ s ∈ C, #s = k) ∧ #A = c ∧
    ∀ s ∈ A, 0 ∈ s ∧ d ∈ s ∧ s ≠ s.image (d - ·))

private theorem bits_test (s : Finset ℕ) (j : ℕ) :
    (bits s).testBit j = true ↔ ∃ i ∈ s, 10 * i = j := by
  have hi : Function.Injective (fun n : ℕ ↦ 10 * n) := by
    intro a b h
    dsimp at h
    omega
  have he : (bits s).bitIndices.toFinset = s.image (10 * ·) := by
    unfold bits
    have h := Finset.toFinset_bitIndices_sum_two_pow (s.image (10 * ·))
    rw [sum_image hi.injOn] at h
    exact h
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, he, mem_image]

private theorem bits_inter (s t : Finset ℕ) :
    bits s &&& bits t = bits (s ∩ t) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, bits_test, bits_test, bits_test]
  constructor
  · rintro ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩⟩
    have : y = x := by omega
    exact ⟨x, mem_inter.mpr ⟨hx, this ▸ hy⟩, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, (mem_inter.mp hx).1, he⟩, ⟨x, (mem_inter.mp hx).2, he⟩⟩

private theorem bits_mod (s : Finset ℕ) (hs : #s < 1023) : bits s % 1023 = #s := by
  have h (t : Finset ℕ) : bits t ≡ #t [MOD 1023] := by
    induction t using Finset.induction_on with
    | empty => simp [bits, Nat.ModEq]
    | @insert a t ha ih =>
      have hp : (2 : ℕ) ^ (10 * a) ≡ 1 [MOD 1023] := by
        rw [pow_mul]
        simpa using (show (2 : ℕ) ^ 10 ≡ 1 [MOD 1023] by decide).pow a
      unfold bits at *
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_comm #t 1]
      exact hp.add ih
  exact Eq.trans (h s) (Nat.mod_eq_of_lt hs)

private theorem decode_bits {s : Finset ℕ} {n : ℕ} (hs : s ⊆ range n) :
    decode n (bits s) = s := by
  ext i
  simp only [decode, mem_filter, bits_test]
  exact ⟨fun ⟨_, x, hx, he⟩ ↦ (by omega : x = i) ▸ hx,
    fun hi ↦ ⟨hs hi, i, hi, rfl⟩⟩

private theorem has_branch {H : Finset ℕ} (ha : IsAdmissible H) (hz : 0 ∈ H)
    {n p : ℕ} (hH : H ⊆ range n) (hp : p.Prime) :
    ∃ T : Finset ℕ, H ⊆ T ∧ bits T ∈ row n p := by
  obtain ⟨a, h⟩ := (isAdmissible_def H).mp ha p hp
  have h₁ : a % p < p := Nat.mod_lt _ hp.pos
  have h₂ : a % p ≠ 0 := fun he ↦ h 0 hz ((Nat.zero_mod p).trans he.symm)
  let T := (range n).filter fun i ↦ i % p ≠ a % p
  refine ⟨T, fun i hi ↦ mem_filter.mpr ⟨hH hi, h i hi⟩, ?_⟩
  apply List.mem_map.mpr
  refine ⟨a % p - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a % p)]

private theorem survives {k n : ℕ} {H : Finset ℕ} (ha : IsAdmissible H) (hz : 0 ∈ H)
    (hk : k ≤ #H) (hd : n < 1023) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    {S : Finset ℕ} (hH : H ⊆ S) (hs : S ⊆ range n) :
    ∃ T : Finset ℕ, H ⊆ T ∧ T ⊆ range n ∧
      bits T ∈ selectRows k (ps.map (row n)) (bits S) := by
  induction ps generalizing S with
  | nil => exact ⟨S, hH, hs, by simp [selectRows]⟩
  | cons p ps ih =>
    obtain ⟨U, hu, hm⟩ := has_branch ha hz (hH.trans hs) (hp p (by simp))
    have hsub : H ⊆ S ∩ U := subset_inter hH hu
    have hr : S ∩ U ⊆ range n := (inter_subset_left).trans hs
    have hcard : #(S ∩ U) < 1023 :=
      (card_le_card hr).trans_lt (by simpa using hd)
    obtain ⟨T, h₁, h₂, h₃⟩ := ih (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) hsub hr
    refine ⟨T, h₁, h₂, ?_⟩
    rw [List.map_cons, selectRows]
    apply List.mem_flatMap.mpr
    refine ⟨bits U, hm, ?_⟩
    rw [bits_inter, bits_mod _ hcard, ite_eq_left (hk.trans (card_le_card hsub))]
    exact h₃

private theorem containing {k d : ℕ} (hd : d + 1 < 1023) {H : Finset ℕ}
    (ha : IsAdmissible H) (hz : 0 ∈ H) (hk : k ≤ #H) (hb : H ⊆ range (d + 1)) :
    ∃ T ∈ candidates k d, H ⊆ T := by
  obtain ⟨T, h₁, h₂, h₃⟩ :=
    survives ha hz hk hd primes (by decide +kernel) hb (Subset.refl _)
  refine ⟨T, ?_, h₁⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨bits T, h₃, decode_bits h₂⟩)

/-- All admissible configurations with at least `k` positions in `[0,d]`. This
definition is independent of the sieving algorithm used to count them. -/
def patterns (k d : ℕ) : Finset (Finset ℕ) :=
  ((range (d + 1)).powerset).filter fun H ↦ IsAdmissible H ∧ k ≤ #H

/-- Membership in the set of configurations, using the endpoint bound directly. -/
theorem mem_patterns {H : Finset ℕ} {k d : ℕ} :
    H ∈ patterns k d ↔ H ⊆ range (d + 1) ∧ IsAdmissible H ∧ k ≤ #H := by
  rw [patterns, mem_filter, mem_powerset]

/-- A lower bound valid under any translation, an exact count on the minimal
interval, and the fact that no optimal configuration is its own reflection. -/
structure Classification (k d c : ℕ) : Prop where
  separated : ∀ H : Finset ℕ, IsAdmissible H → k ≤ #H →
    ∃ a ∈ H, ∃ b ∈ H, a + d ≤ b
  count : #(patterns k d) = c
  extremal : ∀ H ∈ patterns k d, #H = k ∧ 0 ∈ H ∧ d ∈ H ∧ H ≠ H.image (d - ·)

private theorem discharge {k d c : ℕ} (hk : 0 < k) (hd : d + 1 < 1023)
    (hcert : cert k d c = true) : Classification k d c := by
  unfold cert at hcert
  simp only [decide_eq_true_eq] at hcert
  obtain ⟨hcard, hcount, hends⟩ := hcert
  have hit {H : Finset ℕ} (ha : IsAdmissible H) (hz : 0 ∈ H) (hn : k ≤ #H)
      (hb : H ⊆ range (d + 1)) : H ∈ (candidates k d).filter IsAdmissible := by
    obtain ⟨T, ht, hs⟩ := containing hd ha hz hn hb
    have he := eq_of_subset_of_card_le hs ((hcard T ht).le.trans hn)
    exact mem_filter.mpr ⟨he.symm ▸ ht, ha⟩
  have sep (H : Finset ℕ) (ha : IsAdmissible H) (hn : k ≤ #H) :
      ∃ a ∈ H, ∃ b ∈ H, a + d ≤ b := by
    have hp := card_pos.mp (hk.trans_le hn)
    let a := H.min' hp
    let G := H.image (· - a)
    have he : G.image (· + a) = H := by
      rw [show G = H.image (· - a) from rfl, image_image]
      exact (image_congr (g := fun x ↦ x)
        (fun x hx ↦ Nat.sub_add_cancel (min'_le _ x hx))).trans image_id'
    have hG := (isAdmissible_image_add_right_iff (H := G) a).mp (he.symm ▸ ha)
    have hg : k ≤ #G := hn.trans (he ▸ card_image_le (s := G) (f := (· + a)))
    have hz : 0 ∈ G := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
    refine ⟨a, min'_mem _ _, ?_⟩
    by_contra! h
    have hb : G ⊆ range (d + 1) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := h y hy
      exact mem_range.mpr (by omega)
    have hm : d ∈ G := (hends G (hit hG hz hg hb)).2.1
    have hh : d + a ∈ H := he ▸ mem_image_of_mem (fun x ↦ x + a) hm
    exact (h _ hh).ne (Nat.add_comm _ _)
  have he : patterns k d = (candidates k d).filter IsAdmissible := by
    ext H
    rw [mem_patterns]
    constructor
    · rintro ⟨hb, ha, hn⟩
      obtain ⟨a, h₁, b, h₂, h⟩ := sep H ha hn
      have hu := mem_range.mp (hb h₂)
      exact hit ha ((by omega : a = 0) ▸ h₁) hn hb
    · intro hm
      obtain ⟨ht, ha⟩ := mem_filter.mp hm
      refine ⟨?_, ha, (hcard H ht).ge⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      exact filter_subset _ _
  refine ⟨sep, by rw [he]; exact hcount, ?_⟩
  rw [he]
  exact fun H hm ↦ ⟨hcard H (mem_filter.mp hm).1, hends H hm⟩

/-- The classification gives an exact optimum over arbitrary translates of the interval. -/
theorem Classification.least {k d c : ℕ} (h : Classification k d c) (hc : 0 < c) :
    IsLeast {w : ℕ | ∃ H : Finset ℕ, IsAdmissible H ∧ #H = k ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≤ y + w} d := by
  constructor
  · obtain ⟨H, hh⟩ := card_pos.mp (hc.trans_eq h.count.symm)
    obtain ⟨hs, ha, _⟩ := mem_patterns.mp hh
    refine ⟨H, ha, (h.extremal H hh).1, fun x hx y _ ↦ ?_⟩
    have := mem_range.mp (hs hx)
    omega
  · rintro w ⟨H, ha, he, hw⟩
    obtain ⟨a, hx, b, hy, hl⟩ := h.separated H ha he.ge
    exact Nat.le_of_add_le_add_left (hl.trans (hw b hy a hx))

/-- All optimal 50-shift patterns have diameter 246. There are 22 up to translation. -/
theorem fifty : Classification 50 246 22 :=
  discharge (by decide) (by decide) (by decide +kernel)

/-- All optimal 51-shift patterns have diameter 252. There are 22 up to translation. -/
theorem fifty_one : Classification 51 252 22 :=
  discharge (by decide) (by decide) (by decide +kernel)

/-- All optimal 54-shift patterns have diameter 270. There are 26 up to translation. -/
theorem fifty_four : Classification 54 270 26 :=
  discharge (by decide) (by decide) (by decide +kernel)

end TauCeti.SieveMaynard.Diameter

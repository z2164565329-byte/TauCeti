/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.Chebyshev.RieszTriangle
import TauCeti.NumberTheory.SelbergSieve.Prime.Triangular

/-!
# The two outer prime sums

In the first and last triangles one half may contain primes. The weighted
Brun–Titchmarsh estimate bounds that half in terms of its length.
-/

public section

open Real Finset Chebyshev

namespace TauCeti.PrimeIntervals

private theorem prime_sum_le {u v k : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hk : 0 ≤ k) {w f : ℝ → ℝ}
    (hw : ∀ p ∈ Set.Ioc u v, 0 ≤ f p ∧ w p ≤ k * f p / p) :
    weightedPrimeSum u v w ≤
      k * log v / u * ∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, f p := by
  rw [weightedPrimeSum, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hm, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hh⟩ := mem_Ioc.mp hm
  have hlo := (Nat.floor_lt hu.le).mp hl
  have hup := (Nat.le_floor_iff (hu.le.trans huv)).mp hh
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
  obtain ⟨h₂, h₃⟩ := hw p ⟨hlo, hup⟩
  calc
    _ ≤ log p * (k * f p / u) := mul_le_mul_of_nonneg_left
      (h₃.trans (div_le_div_of_nonneg_left (mul_nonneg hk h₂) hu hlo.le)) (log_nonneg h₁)
    _ ≤ log v * (k * f p / u) :=
      mul_le_mul_of_nonneg_right (log_le_log (by positivity) hup) (by positivity)
    _ = _ := by ring

/-- A single expression bounds either outer prime contribution. -/
theorem both_wings {u r : ℝ} (hu : 1 ≤ u) (hr : 1 ≤ r)
    (hl : 32 ≤ log (u * (r - 1))) :
    let v := u * r
    let y := u * (r - 1)
    let B := v * (r - 1) ^ 2 * log v / (log y - 4 * log (log y) - 1)
    weightedPrimeSum u v (fun p ↦ r * (p - u) / p) ≤ B ∧
      weightedPrimeSum u v (fun p ↦ (v - p) / p) ≤ B := by
  intro v y B
  have hu₀ := zero_lt_one.trans_le hu
  have hr₀ := zero_le_one.trans hr
  have huv : u ≤ v := le_mul_of_one_le_right hu₀.le hr
  have hlv := log_nonneg (hu.trans huv)
  have he : u + y = v := by unfold y v; ring
  have ht := sum_prime_endpoint_distances_le_div_log u hl
  dsimp only at ht
  rw [he] at ht
  have hk : 0 ≤ r * log v / u := by positivity
  have hb : r * log v / u * (y ^ 2 / (log y - 4 * log (log y) - 1)) = B := by
    unfold B
    rw [show y ^ 2 = u ^ 2 * (r - 1) ^ 2 from mul_pow ..]
    unfold v
    rw [← mul_div_assoc]
    congr 1
    field_simp
  constructor
  · refine (prime_sum_le (w := fun p ↦ r * (p - u) / p) (f := fun p ↦ p - u)
      hu₀ huv hr₀ (fun p hp ↦ ⟨sub_nonneg.mpr hp.1.le, le_rfl⟩)).trans ?_
    exact (mul_le_mul_of_nonneg_left ht.2 hk).trans_eq hb
  · refine (prime_sum_le (w := fun p ↦ (v - p) / p) (f := fun p ↦ v - p)
      hu₀ huv hr₀ (fun p hp ↦ ⟨sub_nonneg.mpr hp.2, ?_⟩)).trans ?_
    · exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (sub_nonneg.mpr hp.2) hr) (hu₀.trans hp.1).le
    · exact (mul_le_mul_of_nonneg_left ht.1 hk).trans_eq hb

end TauCeti.PrimeIntervals

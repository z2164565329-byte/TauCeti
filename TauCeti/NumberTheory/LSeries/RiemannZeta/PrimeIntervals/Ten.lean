/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Local

/-!
# A prime in ten steps

Suppose the ten consecutive intervals in a geometric progression are empty
of primes. The nine interior triangles then receive no prime contribution.
For the other two, each receives at most the budget for one outer wing.
-/

public section

open Real Chebyshev

namespace TauCeti.PrimeIntervals

namespace Step

variable {R r : ℝ} (s : Step R r)

include s

private theorem ordered {i j : ℕ} (h : i ≤ j) :
    R ^ 2 * r ^ i ≤ R ^ 2 * r ^ j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one_lt.le h) (sq_nonneg _)

private theorem first (i : ℕ) : R ^ 2 ≤ R ^ 2 * r ^ i :=
  le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ s.one_lt.le)

open LFunctions in
private theorem interior (e : ∀ p : ℕ, p.Prime → R ^ 2 < p → R ^ 2 * r ^ 10 < p)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 9) :
    (r - 1) * height R r ≤ zetaZeroDifference r (R ^ 2 * r ^ i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  let u := R ^ 2 * r ^ j
  have hx : R ^ 2 ≤ u := s.first j
  have he : R ^ 2 * r ^ (j + 1) = u * r := by rw [pow_succ r, ← mul_assoc]
  have hu : R ^ 2 ≤ u * r := he ▸ s.first (j + 1)
  have hv : u * r ≤ R ^ 2 * r ^ 10 := he ▸ s.ordered (by omega : j + 1 ≤ 10)
  have hw : u * r * r ≤ R ^ 2 * r ^ 10 := by
    rw [← he, mul_assoc, ← pow_succ]
    exact s.ordered (by omega)
  rw [he, ← sub_zero (height R r)]
  apply s.local_bound hu (hw.trans (s.ordered (by decide))) le_rfl
  rw [weightedPrimeSum_eq_zero (fun p hp hl ↦ hv.trans_lt (e p hp (hx.trans_lt hl))),
    weightedPrimeSum_eq_zero (fun p hp hl ↦ hw.trans_lt (e p hp (hu.trans_lt hl))),
    mul_zero, add_zero]

open LFunctions in
private theorem left (e : ∀ p : ℕ, p.Prime → R ^ 2 < p → R ^ 2 * r ^ 10 < p) :
    (r - 1) * (height R r - cost R r) ≤ zetaZeroDifference r (R ^ 2) := by
  let u := R ^ 2 / r
  have he : u * r = R ^ 2 := div_mul_cancel₀ _ (zero_lt_one.trans s.one_lt).ne'
  have hu := he.ge
  have hw : u * r * r ≤ R ^ 2 * r ^ 10 := by
    rw [he]
    simpa only [pow_one] using s.ordered (by decide : 1 ≤ 10)
  have hl := (s.wings hu (he.le.trans (s.first 11))).1
  have h := s.local_bound hu (hw.trans (s.ordered (by decide))) s.cost_nonneg
  rw [he] at h hl hw
  apply h
  rw [weightedPrimeSum_eq_zero (u := R ^ 2) (fun p hp hq ↦ hw.trans_lt (e p hp hq)),
    add_zero]
  exact hl

open LFunctions in
private theorem right (e : ∀ p : ℕ, p.Prime → R ^ 2 < p → R ^ 2 * r ^ 10 < p) :
    (r - 1) * (height R r - cost R r) ≤ zetaZeroDifference r (R ^ 2 * r ^ 10) := by
  let u := R ^ 2 * r ^ 9
  have he : R ^ 2 * r ^ 10 = u * r := by rw [pow_succ r, ← mul_assoc]
  have hu : R ^ 2 ≤ u * r := he ▸ s.first 10
  have hv : u * r * r ≤ R ^ 2 * r ^ 11 := by rw [← he, mul_assoc, ← pow_succ]
  rw [he]
  apply s.local_bound hu hv s.cost_nonneg
  rw [weightedPrimeSum_eq_zero (u := u) (v := u * r)
    (fun p hp hl ↦ he.ge.trans_lt (e p hp ((s.first 9).trans_lt hl))), zero_add]
  exact (s.wings (hu.trans (le_mul_of_one_le_right ((sq_nonneg R).trans hu) s.one_lt.le)) hv).2

/-- Under RH the geometric progression must encounter a prime. -/
theorem ten (h : RiemannHypothesis) :
    ∃ p : ℕ, p.Prime ∧ R ^ 2 < p ∧ (p : ℝ) ≤ R ^ 2 * r ^ 10 := by
  by_contra! e
  exact s.exclude h (s.interior e) (s.left e) (s.right e)

end Step

/-- The seven-eighths bound above the transition point. -/
theorem large (h : RiemannHypothesis) {x : ℝ} (hx : exp 64 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 / 8 * √x * log x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hR := sqrt_pos.mpr hx₀
  have hl := log_le_log (exp_pos _) hx
  rw [log_exp] at hl
  let r := 1 + (7 / 40 * log (√x) - 1 / 1000) / √x
  have s : Step (√x) r := by
    refine ⟨hR, ?_, ?_⟩
    · rw [log_sqrt hx₀.le]; linarith only [hl]
    · unfold r
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hR.ne']
  obtain ⟨p, hp, h₁, h₂⟩ := s.ten h
  have h₃ := h₂.trans s.width
  rw [sq_sqrt hx₀.le] at h₁ h₃
  rw [log_sqrt hx₀.le] at h₃
  exact ⟨p, hp, h₁, h₃.trans_eq (by ring)⟩

end TauCeti.PrimeIntervals

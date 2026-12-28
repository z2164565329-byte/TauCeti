/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Size

/-!
# Geometry of eleven consecutive triangles

The centers are `R², R²r, …, R²r¹⁰`. The full support has one extra
geometric step on each side. The central ten steps have total width
at most `(7/4) R log R`.
-/

public section

open Real

namespace TauCeti.PrimeIntervals

/-- The choice of ratio for the large range, where `R` denotes the square root
of the starting point. -/
structure Step (R r : ℝ) : Prop where
  pos : 0 < R
  large : 32 ≤ log R
  shift : (r - 1) * R = 7 / 40 * log R - 1 / 1000

namespace Step

variable {R r : ℝ} (s : Step R r)

include s

theorem size : 35184372088832 ≤ R := size_of_log_thirty_two s.pos s.large

theorem log_sq : (log R + 1) ^ 2 ≤ R / 100000000 :=
  log_size_thirty_two s.pos s.large

theorem lower : 5 ≤ (r - 1) * R := by linarith [s.shift, s.large]

theorem upper : (r - 1) * R ≤ log R := by linarith [s.shift, s.large]

theorem one_lt : 1 < r :=
  sub_pos.mp (pos_of_mul_pos_left (by linarith [s.lower] : 0 < (r - 1) * R) s.pos.le)

theorem tiny_log : (r - 1) * log R ≤ 1 / 100000000 := by
  apply le_of_mul_le_mul_right _ s.pos
  rw [mul_right_comm]
  nlinarith [s.log_sq, s.large, mul_le_mul_of_nonneg_right s.upper
    (show 0 ≤ log R by linarith [s.large])]

theorem tiny : r - 1 ≤ 1 / 100000000 := by
  nlinarith [s.one_lt, s.tiny_log, s.large]

theorem pow_bound (i : ℕ) (hi : i ≤ 37) :
    r ^ i ≤ 1 + 2 * i * (r - 1) ∧ r ^ i ≤ 2 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    have hc := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr s.one_lt.le)
    have hd : r ^ (i + 1) ≤ 1 + 2 * ((i + 1 : ℕ) : ℝ) * (r - 1) := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨hd, hd.trans ?_⟩
    have hh : ((i + 1 : ℕ) : ℝ) ≤ 37 := by exact_mod_cast hi
    nlinarith [s.tiny, s.one_lt]

private theorem pow_ten_aux (i : ℕ) (hi : i ≤ 10) :
    r ^ i ≤ 1 + i * (r - 1) * (1 + 20 * (r - 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha := ih (by omega)
    have hb : r ^ i ≤ 1 + 20 * (r - 1) := by
      have hh : (i : ℝ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
      nlinarith [(s.pow_bound i (by omega)).1, s.one_lt]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ha, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr s.one_lt.le)]

/-- The quadratic error in ten steps is smaller than the fixed shift. -/
theorem width : R ^ 2 * r ^ 10 ≤ R ^ 2 + 7 / 4 * R * log R := by
  have hp := mul_le_mul_of_nonneg_left (s.pow_ten_aux 10 le_rfl) (sq_nonneg R)
  norm_num only [Nat.cast_ofNat] at hp
  have he := congrArg (fun z ↦ R * z) s.shift
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr s.one_lt.le) s.pos.le)
    (show (r - 1) * R ≤ log R + 1 by linarith [s.upper]) 2
  linarith only [hp, he, hs, s.log_sq, s.pos]

/-- The entire support fits inside a slightly longer additive interval. -/
theorem support : R ^ 2 * r ^ 11 ≤ R ^ 2 + 4 * R * log R := by
  have hp := mul_le_mul_of_nonneg_left (s.pow_bound 11 (by decide)).1 (sq_nonneg R)
  norm_num only [Nat.cast_ofNat] at hp
  have he := congrArg (fun z ↦ R * z) s.shift
  linarith only [hp, he, s.pos, mul_nonneg s.pos.le (show 0 ≤ log R by linarith [s.large])]

theorem support_ratio : R ^ 2 * r ^ 11 ≤ (1 + 1 / 1000000) * R ^ 2 := by
  rw [mul_comm (R ^ 2)]
  refine mul_le_mul_of_nonneg_right ((s.pow_bound 11 (by decide)).1.trans ?_) (sq_nonneg R)
  norm_num only [Nat.cast_ofNat]
  linarith [s.tiny]

theorem support_upper {v : ℝ} (h : v ≤ R ^ 2 * r ^ 11) :
    √v ≤ R + 3 * log R := by
  have h₀ : 0 ≤ log R := by linarith [s.large]
  exact sqrt_le_iff.mpr ⟨by linarith [s.pos], by
    nlinarith [s.support, mul_nonneg s.pos.le h₀]⟩

theorem support_lower {u : ℝ} (h : R ^ 2 ≤ u * r) :
    R - log R ≤ √u := by
  have hr := zero_lt_one.trans s.one_lt
  have hm : (R - log R) * r ≤ R := by nlinarith [s.upper, s.one_lt, s.large]
  have hh : 0 ≤ R - log R := by nlinarith [s.log_sq, s.size, sq_nonneg (log R)]
  refine le_sqrt_of_sq_le ?_
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ ((R - log R) * r) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [s.one_lt]) (sq_nonneg _)
    _ ≤ R ^ 2 := pow_le_pow_left₀ (mul_nonneg hh hr.le) hm _
    _ ≤ _ := h

end Step

end TauCeti.PrimeIntervals

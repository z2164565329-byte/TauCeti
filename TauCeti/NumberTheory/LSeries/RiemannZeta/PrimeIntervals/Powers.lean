/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.Chebyshev.ShortPowers
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Size

/-!
# Higher prime powers in the two interval estimates

On the bounded range the error allowance depends on the size of the endpoint.
For the sum of translates, the estimate also covers the two outer triangles.
-/

public section

open Real
open scoped Chebyshev

namespace TauCeti.PrimeIntervals

private theorem log_root_le {R y : ℝ} (hr : 0 < R) (hy : 1 ≤ y) (hu : y ≤ 2 * R ^ 2) :
    log √y ≤ log R + 1 := by
  have hs : √y ≤ 2 * R := sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩
  have h := log_le_log (sqrt_pos.mpr (zero_lt_one.trans_le hy)) hs
  rw [log_mul (by norm_num) hr.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem change_le {x y R B D : ℝ} (hr : 0 < R) (hxy : x ≤ y) (hy : 1 ≤ y)
    (hu : y ≤ 2 * R ^ 2) (hw : √y - √x + 1 ≤ D * (log R + 1)) (hB : y ≤ B ^ 3) :
    ψ y - θ y - (ψ x - θ x) ≤ D * (log R + 1) ^ 2 + 14 / 5 * B := by
  refine (Chebyshev.psi_sub_theta_change_le_of_cube hxy hy hB).trans ?_
  rw [sq, ← mul_assoc]
  have hv : 0 ≤ √y - √x + 1 := by linarith [sqrt_le_sqrt hxy]
  exact add_le_add_left (mul_le_mul hw (log_root_le hr hy hu)
    (log_nonneg (one_le_sqrt.mpr hy)) (hv.trans hw)) _

theorem powers_single {x y : ℝ} (hR : 256 ≤ √x) (hxy : x ≤ y)
    (hw : y ≤ x + 2 * √x * log (√x)) :
    ψ y - θ y - (ψ x - θ x) ≤
      (if log (√x) ≤ 18 then 3 / 4 else 1 / 20) * √x := by
  have hr : 0 < √x := by linarith
  have hs := sq_sqrt (sqrt_pos.mp hr).le
  have hl := log_large hR
  have ht := log_size hR
  have hv : 16 * log (√x) ≤ √x := by nlinarith [sq_nonneg (log (√x) - 1)]
  have hy : 1 ≤ y := by nlinarith
  have hsy : √y ≤ √x + log (√x) :=
    sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (log (√x))]⟩
  have hb : y ≤ 9 / 8 * (√x) ^ 2 := by nlinarith
  have hc {B : ℝ} (hB : y ≤ B ^ 3) := change_le (x := x) (D := 1) hr hxy hy
    (by nlinarith : y ≤ 2 * (√x) ^ 2) (by linarith) hB
  split_ifs with h
  · have hg : y ≤ (√x / 6) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg (√x))]
    linarith [hc hg]
  · have hh := le_of_not_ge h
    have hg : y ≤ (√x / 100) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (size_of_log_eighteen hr hh) (sq_nonneg (√x))]
    linarith [hc hg, log_size_eighteen hr hh]

theorem powers_extended {x y R : ℝ} (hr : 0 < R) (hl : 32 ≤ log R)
    (hxy : x ≤ y) (hy : 1 ≤ y) (hu : y ≤ 2 * R ^ 2)
    (hx : R - log R ≤ √x) (hy' : √y ≤ R + 3 * log R) :
    ψ y - θ y - (ψ x - θ x) ≤ R / 1000 := by
  have hc : y ≤ (R / 5000) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right (size_of_log_thirty_two hr hl) (sq_nonneg R)]
  have h := change_le (D := 4) hr hxy hy hu (by linarith) hc
  linarith [log_size_thirty_two hr hl]

end TauCeti.PrimeIntervals

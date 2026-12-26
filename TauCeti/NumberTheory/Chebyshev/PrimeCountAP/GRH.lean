/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.PrimeCountAP.PowerSaving
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.Analysis.Meromorphic.ZeroFree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.Chebyshev.Character.Error
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem.PowerSaving

/-!
# The von Koch bound in arithmetic progressions

Use a constant averaged over characters at the original level. No change of level
occurs in Fourier inversion. All three error bounds hold at every real cutoff at
least two, uniformly in the reduced class and the admissible exponent. The GRH
specializations assume the hypothesis only for characters at the given level.
-/

public section

open Asymptotics Filter TauCeti DirichletCharacter

namespace Chebyshev

open TauCeti.Real (logIntegral)

/-- Average the constants at the original level, with no loss in the exponent. -/
theorem exists_abs_psiAP_sub_le_of_zeroFreeRightOf (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 0 ≤ σ →
      (∀ χ : DirichletCharacter ℂ q, ZeroFreeRightOf σ χ.LFunction) →
      ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
        |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 := by
  classical
  choose C hC h using fun χ : DirichletCharacter ℂ q ↦
    χ.exists_norm_sum_mul_vonMangoldt_sub_le_of_zeroFreeRightOf
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : 0 < ∑ χ, C χ := Finset.sum_pos (fun χ _ ↦ hC χ) Finset.univ_nonempty
  refine ⟨(∑ χ, C χ) / q.totient, div_pos hc hφ, fun {σ} hσ hz {a} ha {x} hx ↦ ?_⟩
  refine (abs_psiAP_sub_div_totient_le_mean_char_error ha x).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ ↦ h χ hσ (hz χ) hx) hφ.le

/-- The fixed-modulus prime-power estimate with any positive power loss. -/
theorem psiAP_isBigO_of_dirichletGRH {q : ℕ} [NeZero q]
    (h : ∀ χ : DirichletCharacter ℂ q, DirichletGRH χ)
    {a : ZMod q} (ha : IsUnit a) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ psiAP q a x - x / q.totient) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  obtain ⟨C, _, hb⟩ := exists_abs_psiAP_sub_le_of_zeroFreeRightOf q
  have hs : (fun x ↦ psiAP q a x - x / q.totient) =O[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have := two_pos.trans_le hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 2), ← mul_assoc]
    exact hb (by norm_num) (fun χ ↦ (dirichletGRH_iff_zeroFreeRightOf χ).mp (h χ)) ha hx
  have hl := (isLittleO_log_rpow_rpow_atTop 2 hε).isBigO
  refine hs.trans (((isBigO_refl (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop).mul hl).congr' ?_ ?_)
  · filter_upwards with x
    rw [Real.rpow_two]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_add hx]

/-- Simultaneous bounds, uniform both in the reduced class and in the exponent. -/
theorem exists_primeAP_error_bounds_of_zeroFreeRightOf (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 1 / 2 ≤ σ →
      (∀ χ : DirichletCharacter ℂ q, ZeroFreeRightOf σ χ.LFunction) →
      ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
        |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |thetaAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ C * x ^ σ * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_abs_psiAP_sub_le_of_zeroFreeRightOf q
  refine ⟨5 * C + 28, by positivity, fun {σ} hσ hz {a} ha {x} hx ↦ ?_⟩
  have hψ {t : ℝ} (ht : 2 ≤ t) := h (by linarith : 0 ≤ σ) hz ha ht
  have hp := Real.rpow_nonneg (two_pos.trans_le hx).le σ
  refine ⟨(hψ hx).trans ?_, (abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le
    hx hσ (hψ hx)).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (sq_nonneg _)
  · exact abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le hx hσ hC.le
      fun _ ht ↦ hψ ht.1

/-- The prime number theorem in arithmetic progressions with the von Koch errors.
Only characters modulo the fixed modulus occur in the hypothesis. -/
theorem exists_primeAP_error_bounds_of_dirichletGRH (q : ℕ) [NeZero q]
    (hg : ∀ χ : DirichletCharacter ℂ q, DirichletGRH χ) :
    ∃ C > (0 : ℝ), ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * √x * Real.log x ^ 2 ∧
      |thetaAP q a x - x / q.totient| ≤ C * √x * Real.log x ^ 2 ∧
      |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ C * √x * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_primeAP_error_bounds_of_zeroFreeRightOf q
  refine ⟨C, hC, fun {a} ha {x} hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h le_rfl (fun χ ↦ (dirichletGRH_iff_zeroFreeRightOf χ).mp (hg χ)) ha hx

/-- The usual counting function for primes in a reduced residue class, with an
error of order at most `√x log x`. -/
theorem primeCountAP_sub_logIntegral_div_totient_isBigO_of_dirichletGRH
    {q : ℕ} [NeZero q] (hg : ∀ χ : DirichletCharacter ℂ q, DirichletGRH χ)
    {a : ZMod q} (ha : IsUnit a) :
    (fun x : ℝ ↦ (primeCountAP q a x : ℝ) - logIntegral x / q.totient) =O[atTop]
      (fun x : ℝ ↦ √x * Real.log x) := by
  obtain ⟨C, _, h⟩ := exists_primeAP_error_bounds_of_dirichletGRH q hg
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have := Real.log_pos (one_lt_two.trans_le hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ √x * Real.log x), ← mul_assoc]
  exact (h ha hx).2.2

end Chebyshev

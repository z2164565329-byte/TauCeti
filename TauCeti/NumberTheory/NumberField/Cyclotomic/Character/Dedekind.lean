/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Abelian
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Character.Artin
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive

/-!
# The characters in the Dedekind zeta function of an abelian number field

The characters of the Galois group of the embedded field correspond to the
characters at the ambient level that are trivial on the fixing subgroup.
The principal character supplies the Riemann zeta factor. For nested subfields
the difference of the two character sets supplies an entire relative factor.
Thus zeros persist with multiplicity in any tower of abelian extensions of ℚ.
-/

public section

open IsCyclotomicExtension.Rat DirichletCharacter NumberField Finset

namespace TauCeti.LFunctions

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]

open Classical in
/-- Full factorization in terms of the level characters trivial on the fixing subgroup.
This includes every character of conductor properly dividing the level that is trivial there. -/
theorem dedekindZetaC_eq_prod_ker_le (e : K →ₐ[ℚ] L) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s = ∏ χ : DirichletCharacter ℂ N with
      (e.fieldRange.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker, χ.primitiveCharacter.LFunction s := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let A := intermediateFieldEquivSubgroupChar N L ℂ e.fieldRange
  have hmem (χ : DirichletCharacter ℂ N) : χ ∈ univ.filter
      (fun χ : DirichletCharacter ℂ N ↦ (e.fieldRange.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker) ↔
        χ ∈ A := by
    simp only [mem_filter, mem_univ, true_and, A,
      e.fieldRange.mem_intermediateFieldEquivSubgroupChar_iff_ker_le]
  rw [dedekindZetaC_eq_prod_LFunction_of_cyclotomicEmbedding (N := N) e hs, prod_subtype _ hmem]
  exact Fintype.prod_equiv (e.fieldRange.cyclotomicArtinCharEquiv N ℂ).toEquiv _ _
    fun χ ↦ by
      change _ = LFunction (primitiveCharacter (e.fieldRange.cyclotomicArtinCharEquiv N ℂ χ).val) s
      rw [IntermediateField.coe_cyclotomicArtinCharEquiv_apply]

/-- ERH for the embedded field requires precisely RH and the GRH statements for
the nonprincipal level characters trivial on the fixing subgroup. -/
theorem dedekindERH_iff_riemannHypothesis_and_dirichletGRH (e : K →ₐ[ℚ] L) :
    DedekindERH K ↔ RiemannHypothesis ∧ ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      (e.fieldRange.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker → DirichletGRH χ := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let f := e.fieldRange.cyclotomicArtinCharEquiv N ℂ
  have hgrh : DedekindERH K ↔ ∀ χ : DirichletCharacter ℂ N,
      (e.fieldRange.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker → DirichletGRH χ := by
    rw [dedekindERH_iff_dirichletGRH_of_cyclotomicEmbedding (N := N) e]
    simp only [← e.fieldRange.mem_intermediateFieldEquivSubgroupChar_iff_ker_le]
    constructor
    · intro h χ hχ
      obtain ⟨φ, hφ⟩ := f.surjective ⟨χ, hχ⟩
      have he : (f φ).val = χ := congrArg Subtype.val hφ
      rw [← he]
      simpa only [f, IntermediateField.coe_cyclotomicArtinCharEquiv_apply] using h φ
    · intro h φ
      simpa only [f, IntermediateField.coe_cyclotomicArtinCharEquiv_apply] using
        h _ (f φ).property
  rw [hgrh]
  constructor
  · intro h
    have hm := (e.fieldRange.mem_intermediateFieldEquivSubgroupChar_iff_ker_le
      (1 : DirichletCharacter ℂ N)).mp (Subgroup.one_mem _)
    exact ⟨dirichletGRH_one_iff.mp (h 1 hm), fun χ _ ↦ h χ⟩
  · rintro ⟨h, hχ⟩ χ hm
    by_cases h1 : χ = 1
    · exact h1.symm ▸ dirichletGRH_one_iff.mpr h
    exact hχ χ h1 hm

variable {F : Type*} [Field F] [NumberField F]

/-- In one ambient cyclotomic field, the quotient between nested subfields is
a product of primitive L-functions of nonprincipal characters. -/
theorem exists_differentiable_dedekindZetaC_quotient_of_cyclotomicEmbedding
    {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L] (e : F →ₐ[ℚ] K) (i : K →ₐ[ℚ] L) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ dedekindZetaC K = dedekindZetaC F * g := by
  classical
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let A := intermediateFieldEquivSubgroupChar N L ℂ
  let S (E : IntermediateField ℚ L) := univ.filter
    (fun χ : DirichletCharacter ℂ N ↦ (E.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker)
  have hmem (E : IntermediateField ℚ L) (χ : DirichletCharacter ℂ N) :
      χ ∈ S E ↔ χ ∈ A E := by
    simp only [S, mem_filter, mem_univ, true_and, A,
      E.mem_intermediateFieldEquivSubgroupChar_iff_ker_le]
  have hr : (i.comp e).fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  have hs : S (i.comp e).fieldRange ⊆ S i.fieldRange := by
    intro χ hχ
    exact (hmem _ χ).mpr (A.monotone hr ((hmem _ χ).mp hχ))
  refine ⟨fun s ↦ ∏ χ ∈ S i.fieldRange \ S (i.comp e).fieldRange,
    χ.primitiveCharacter.LFunction s, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun χ hχ ↦ differentiable_LFunction ?_
    intro h
    apply (mem_sdiff.mp hχ).2
    rw [χ.primitiveCharacter_eq_one_iff.mp h, hmem]
    exact Subgroup.one_mem _
  · ext s
    rw [Pi.mul_apply]
    by_cases h : s = 1
    · simp [h]
    rw [dedekindZetaC_eq_prod_ker_le (N := N) i h,
      dedekindZetaC_eq_prod_ker_le (N := N) (i.comp e) h, mul_comm]
    exact (prod_sdiff (f := fun χ ↦ χ.primitiveCharacter.LFunction s) hs).symm

variable {E : Type} [Field E] [NumberField E] [IsAbelianGalois ℚ E]

/-- The Aramata quotient is entire for any subfield of an abelian extension of ℚ. -/
theorem exists_differentiable_dedekindZetaC_quotient_of_isAbelianGalois (e : F →ₐ[ℚ] E) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ dedekindZetaC E = dedekindZetaC F * g := by
  obtain ⟨n, hn, ⟨i⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber E
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact exists_differentiable_dedekindZetaC_quotient_of_cyclotomicEmbedding (N := n) e i

/-- Signed orders increase along embeddings into abelian fields, even at the common pole. -/
theorem meromorphicOrderAt_dedekindZetaC_le_of_isAbelianGalois (e : F →ₐ[ℚ] E) (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC F) s ≤ meromorphicOrderAt (dedekindZetaC E) s := by
  obtain ⟨g, hg, he⟩ := exists_differentiable_dedekindZetaC_quotient_of_isAbelianGalois e
  rw [he, meromorphicOrderAt_mul (meromorphic_dedekindZetaC F s) (hg.analyticAt s).meromorphicAt]
  exact le_add_of_nonneg_right (hg.analyticAt s).meromorphicOrderAt_nonneg

/-- Dedekind ERH for an abelian field descends to each of its subfields. -/
theorem dedekindERH_of_isAbelianGalois_of_embedding (e : F →ₐ[ℚ] E) (h : DedekindERH E) :
    DedekindERH F := by
  obtain ⟨g, -, he⟩ := exists_differentiable_dedekindZetaC_quotient_of_isAbelianGalois e
  rw [dedekindERH_iff_mem_Ioo] at h ⊢
  intro s hs hz
  apply h s hs
  rw [he, Pi.mul_apply, hz, zero_mul]

end TauCeti.LFunctions

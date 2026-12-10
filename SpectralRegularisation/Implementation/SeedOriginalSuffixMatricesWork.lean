module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixPairWork

@[expose] public section

/-! Matrix-word transport across the actual prefix-preserving allocations.
The old matrix-prefix theorem is reused with attribution and no new backend. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffixMatrices
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement

theorem pair_matrix {q R : ℕ} {initial s inv : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv) (pointer : ℕ)
    (hPointer : inv.indices pointer=initial.indices pointer)
    (hSpan : initial.indices pointer+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix inv.memory (inv.indices pointer) (initial.indices 0)=
      readMatrix initial.memory (initial.indices pointer) (initial.indices 0) := by
  rw [hPointer]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ hSpan
    (NLASeedOriginalSuffixPair.prefix_memory hS hI)

theorem product_matrix {initial final : MachineState}
    (h : NLARootSeedOriginalProductsExecution.Result initial final) (pointer : ℕ)
    (hPointer : final.indices pointer=initial.indices pointer)
    (hSpan : initial.indices pointer+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices pointer) (initial.indices 0)=
      readMatrix initial.memory (initial.indices pointer) (initial.indices 0) := by
  rw [hPointer]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ hSpan
    (fun x hx=>h.memory_frame x (Or.inl hx))

theorem product_high {initial final : MachineState}
    (h : NLARootSeedOriginalProductsExecution.Result initial final) (pointer : ℕ)
    (hLow : 47200 ≤ pointer) (hHigh : pointer < 102000 ∨ 103000 ≤ pointer)
    (hX : pointer≠91084) (hY : pointer≠91085) (hB : pointer≠91086) (hFront : pointer≠91087) :
    final.indices pointer=initial.indices pointer :=
  h.high_indices pointer hLow hHigh hX hY hB hFront

theorem final_basis {q R : ℕ} {initial s inv final : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv)
    (hP : NLARootSeedOriginalProductsExecution.Result inv final) :
    readMatrix final.memory (final.indices 91082) (initial.indices 0)=
      readMatrix inv.memory (inv.indices 91082) (initial.indices 0) := by
  have hs:=NLASeedOriginalSuffixPair.basis_span hS hI
  have h:=product_matrix hP 91082
    (product_high hP 91082 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)) hs
  rw [←NLASeedOriginalSuffixPair.dimension hS hI]
  exact h

theorem final_inverse {q R : ℕ} {initial s inv final : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv)
    (hP : NLARootSeedOriginalProductsExecution.Result inv final) :
    readMatrix final.memory (final.indices 91083) (initial.indices 0)=
      readMatrix inv.memory (inv.indices 91083) (initial.indices 0) := by
  have h:=product_matrix hP 91083
    (product_high hP 91083 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)) hI.inverse_span
  rw [←NLASeedOriginalSuffixPair.dimension hS hI]
  exact h

theorem generated_basis {q R : ℕ} {initial s inv final : MachineState}
    (hS : NLASeedTriangularSubstitutionAllocated.Result initial s)
    (hI : NLASeedTriangularInverse.Result q R s inv)
    (hP : NLARootSeedOriginalProductsExecution.Result inv final) :
    readMatrix final.memory (final.indices 91082) (initial.indices 0)=
      readMatrix s.memory (s.indices 91082) (initial.indices 0) := by
  rw [final_basis hS hI hP]
  have hm:=hI.basis_preserved hS.basis_span
  rw [←hS.dimension]
  exact hm

end NLASeedOriginalSuffixMatrices
end

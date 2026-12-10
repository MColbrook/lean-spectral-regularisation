module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixStateWork
public import SpectralRegularisation.Implementation.SeedOriginalSuffixMatricesWork

@[expose] public section

/-! Meanings of the actual final six-product outputs in terms of the initial
R,L,U,W,T words and the actual final S and inverse words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLASeedOriginalSuffixMatrices

theorem Result.x {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 91084) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
          readMatrix final.memory (final.indices 91082) (initial.indices 0) := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  have hRMat:=pair_matrix hS hI 18
    (NLASeedOriginalSuffixPair.metadata hS hI 18 (by decide) (by decide) (by decide)) hR
  have hUMat:=pair_matrix hS hI 91063
    (NLASeedOriginalSuffixPair.high_indices hS hI 91063 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hU
  have hBasis:=final_basis hS hI hP
  have hx : readMatrix final.memory (final.indices 91084) (initial.indices 0)=
      readMatrix inv.memory (inv.indices 18) (initial.indices 0)*
        readMatrix inv.memory (inv.indices 91063) (initial.indices 0)*
          readMatrix inv.memory (inv.indices 91082) (initial.indices 0) := by
    rw [←NLASeedOriginalSuffixPair.dimension hS hI]
    exact hP.x
  rw [hRMat,hUMat,←hBasis] at hx
  exact hx

theorem Result.y {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 91085) (initial.indices 0)=
      readMatrix final.memory (final.indices 91083) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 17) (initial.indices 0) := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  have hLMat:=pair_matrix hS hI 17
    (NLASeedOriginalSuffixPair.metadata hS hI 17 (by decide) (by decide) (by decide)) hL
  have hWMat:=pair_matrix hS hI 91064
    (NLASeedOriginalSuffixPair.high_indices hS hI 91064 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hW
  have hInverse:=final_inverse hS hI hP
  have hy : readMatrix final.memory (final.indices 91085) (initial.indices 0)=
      readMatrix inv.memory (inv.indices 91083) (initial.indices 0)*
        readMatrix inv.memory (inv.indices 91064) (initial.indices 0)*
          readMatrix inv.memory (inv.indices 17) (initial.indices 0) := by
    rw [←NLASeedOriginalSuffixPair.dimension hS hI]
    exact hP.y
  rw [hLMat,hWMat,←hInverse] at hy
  exact hy

theorem Result.b {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 91086) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
        readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
          readMatrix initial.memory (initial.indices 91080) (initial.indices 0)*
            readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
              readMatrix initial.memory (initial.indices 17) (initial.indices 0) := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  have hRMat:=pair_matrix hS hI 18
    (NLASeedOriginalSuffixPair.metadata hS hI 18 (by decide) (by decide) (by decide)) hR
  have hLMat:=pair_matrix hS hI 17
    (NLASeedOriginalSuffixPair.metadata hS hI 17 (by decide) (by decide) (by decide)) hL
  have hUMat:=pair_matrix hS hI 91063
    (NLASeedOriginalSuffixPair.high_indices hS hI 91063 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hU
  have hWMat:=pair_matrix hS hI 91064
    (NLASeedOriginalSuffixPair.high_indices hS hI 91064 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hW
  have hTMat:=pair_matrix hS hI 91080
    (NLASeedOriginalSuffixPair.high_indices hS hI 91080 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hT
  have hb : readMatrix final.memory (final.indices 91086) (initial.indices 0)=
      readMatrix inv.memory (inv.indices 18) (initial.indices 0)*
        readMatrix inv.memory (inv.indices 91063) (initial.indices 0)*
          readMatrix inv.memory (inv.indices 91080) (initial.indices 0)*
            readMatrix inv.memory (inv.indices 91064) (initial.indices 0)*
              readMatrix inv.memory (inv.indices 17) (initial.indices 0) := by
    rw [←NLASeedOriginalSuffixPair.dimension hS hI]
    exact hP.b
  rw [hRMat,hLMat,hUMat,hWMat,hTMat] at hb
  exact hb

end NLASeedOriginalSuffix
end

module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationCallerWork

@[expose] public section

/-! Explicit-dimension output boundary for the executed candidate normalizer.
The dimension is checked from the actual input word; none of these records
is supplied as an oracle to the fixed program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationBoundary
open DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASourceDiagonalisationAccuracy NLARootSeedPhysicalGramVector
open scoped Matrix.Norms.L2Operator

structure Result (n : ℕ) (initial final : MachineState) (D : SourceData n 1 1)
    (z : Fin n → ℂ) (C : Choices D z) : Prop where
  dimension : final.indices 0=n
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  bits : final.indices 4500=initial.indices 4500
  old_x_pointer : final.indices 91084=initial.indices 91084
  old_y_pointer : final.indices 91085=initial.indices 91085
  right_pointer : final.indices 91088=initial.indices 31+6*(n*n)
  auxiliary_pointer : final.indices 91089=initial.indices 31+4*(n*n)
  factor_pointer : final.indices 91090=initial.indices 31+8*(n*n)
  end_pointer : final.indices 91091=initial.indices 31+8*(n*n)+2*n
  frontier : final.indices 31=final.indices 91091
  basis : NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 91088) n=candidateBasis C
  estimate : C.estimate=(fun j=>final.memory (final.indices 91090+2*j.val))
  factor_positive : ∀ j : Fin n,0 < final.memory (final.indices 91090+2*j.val)
  column_window : ∀ j : Fin n,
    (8/9:ℝ) ≤ ‖matrixColumn n (final.indices 91088) final.memory j‖ ∧
    ‖matrixColumn n (final.indices 91088) final.memory j‖ ≤ 1
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  indices : ∀ i,90000 ≤ i → (i < 103000 ∨ 105000 ≤ i) →
    (i < 122000 ∨ 122200 ≤ i) →
    i≠91088 → i≠91089 → i≠91090 → i≠91091 → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → final.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a

theorem program_correct (n : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (hn : initial.indices 0=n)
    (hX : initial.indices 15+2*n*n ≤ initial.indices 31)
    (hY : initial.indices 16+2*n*n ≤ initial.indices 31)
    (D : SourceData n 1 1) (z : Fin n → ℂ)
    (hWords : ∀ i j : Fin n,
      NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 15) n i j=
        sourceRight D (z j) 0 i 0)
    (hAccuracy : ∀ j,‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n)) :
    ∃ (ticks : ℕ) (final : MachineState) (C : Choices D z),
      execute NLARootCandidateNormalizationCaller.program ticks initial=some final ∧
      Halted NLARootCandidateNormalizationCaller.program final ∧
      final.pc=NLARootCandidateNormalizationCaller.size ∧
      ticks ≤ 1200*(n+1)^2 ∧ Result n initial final D z C := by
  subst n
  have hX' : initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 := by
    simpa only [Nat.mul_assoc] using hX
  have hY' : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 := by
    simpa only [Nat.mul_assoc] using hY
  obtain ⟨ticks,final,C,he,hh,hpc,ht,h0,h1,h2,hBits,hOldX,hOldY,hX,hY,hFactors,hEnd,
    hFront,hBasis,hEstimate,hPositive,hWindow,hMeta,hHigh,hReals,hMemory⟩:=
      NLARootCandidateNormalizationCaller.program_correct initial hp hX' hY' D z hWords hAccuracy
  exact ⟨ticks,final,C,he,hh,hpc,ht,
    ⟨h0,h1,h2,hBits,hOldX,hOldY,hX,hY,hFactors,hEnd,hFront,hBasis,hEstimate,
      hPositive,hWindow,hMeta,hHigh,hReals,hMemory⟩⟩

end NLARootCandidateNormalizationBoundary
end

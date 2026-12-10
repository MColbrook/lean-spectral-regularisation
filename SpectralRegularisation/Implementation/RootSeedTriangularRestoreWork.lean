module

public import SpectralRegularisation.Implementation.RootSeedTriangularProductsWork

@[expose] public section

/-! Restore the original low metadata after actual U/W/T construction and
publish the three matrix pointers and the new live allocation frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularRestore
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedTriangularProgram NLARootSeedTriangularCache
  NLARootSeedTriangularState NLARootSeedTriangularViews NLARootSeedPhysicalGramVector
  NLARootSeedGramMatrices

structure Result (n source output : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  unitary_pointer : final.indices 91063=output+2*(n*n)+4*n
  dual_pointer : final.indices 91064=output+4*(n*n)+4*n
  triangular_pointer : final.indices 91065=output+8*(n*n)+4*n
  frontier_pointer : final.indices 91066=output+10*(n*n)+4*n
  live_frontier : final.indices 31=output+10*(n*n)+4*n
  frontier_advance : initial.indices 31 ≤ final.indices 31
  precision : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i ≠ 31 → final.indices i=initial.indices i
  basis : Basis n output (matrixColumn n source initial.memory) final.memory
  unitary : readMatrix final.memory (final.indices 91063) n=columns (outputColumn n output final.memory)
  dual : readMatrix final.memory (final.indices 91064) n=NLARootSeedGramMatrices.dual (outputColumn n output final.memory)
  triangular : readMatrix final.memory (final.indices 91065) n=
    conjugated (readMatrix initial.memory (initial.indices 34) n) (outputColumn n output final.memory)
  frame : Frame output (output+10*(n*n)+4*n) initial final

theorem restore_correct (n source output : ℕ) (initial input : MachineState)
    (hn : initial.indices 0=n) (hFrontier : initial.indices 31 ≤ output)
    (h : NLARootSeedTriangularProductData.Result n source output initial input) :
    ∃ final,ChainExecution [program restoreAssignments] input 28 final ∧ Result n source output initial final := by
  let prepared := {input with pc:=0}
  let final := run restoreAssignments prepared
  have hSetup := program_correct restoreAssignments prepared rfl
  have hExec : execute (program restoreAssignments) 27 {input with pc:=0}=some final := by
    simpa only [(assignment_lengths).2.2.2.2.2.2] using hSetup.1
  have hCache : Cache initial prepared := h.cache.transfer (fun _ _ => rfl)
  rcases restore_values initial prepared hCache with ⟨h0,h4500,h31,h63,h64,h65,h66⟩
  have hU : final.indices 91063=output+2*(n*n)+4*n := h63.trans h.storage.unitary
  have hW : final.indices 91064=output+4*(n*n)+4*n := by
    calc
      final.indices 91064=(output+2*(n*n)+4*n)+2*(n*n) := h64.trans h.storage.dual
      _=output+4*(n*n)+4*n := by ring
  have hT : final.indices 91065=output+8*(n*n)+4*n := by
    calc
      final.indices 91065=(output+2*(n*n)+4*n)+6*(n*n) := h65.trans h.storage.triangular
      _=output+8*(n*n)+4*n := by ring
  have hEnd : final.indices 91066=output+10*(n*n)+4*n := by
    calc
      final.indices 91066=(output+2*(n*n)+4*n)+8*(n*n) := h66.trans h.storage.frontier
      _=output+10*(n*n)+4*n := by ring
  have hLive : final.indices 31=output+10*(n*n)+4*n := by
    calc
      final.indices 31=(output+2*(n*n)+4*n)+8*(n*n) := h31.trans h.storage.frontier
      _=output+10*(n*n)+4*n := by ring
  have hm : final.memory=input.memory := run_memory restoreAssignments prepared
  have hBasis : Basis n output (matrixColumn n source initial.memory) final.memory := by
    rw [hm]
    exact h.basis
  have hFrame : Frame output (output+10*(n*n)+4*n) initial final := by
    have hs := ssa_frame output (output+10*(n*n)+4*n) restoreAssignments prepared (by simp)
    exact h.frame.trans ⟨hs.memory,hs.indices,hs.reals⟩
  refine ⟨final,?_,⟨h0.trans hn,hU,hW,hT,hEnd,hLive,by omega,h4500,?_,hBasis,?_,?_,?_,hFrame⟩⟩
  · have ht : 28=27+1+0 := by decide
    rw [ht]
    exact .cons _ [] input final final 27 0 hExec hSetup.2.1 (.nil final)
  · exact restore_metadata initial prepared hCache
  · rw [hU,hm]
    exact h.unitary
  · rw [hW,hm]
    exact h.dual
  · rw [hT,hm]
    exact h.triangular

end NLARootSeedTriangularRestore
end

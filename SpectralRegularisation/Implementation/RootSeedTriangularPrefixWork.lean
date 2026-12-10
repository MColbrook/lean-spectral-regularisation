module

public import SpectralRegularisation.Implementation.RootSeedTriangularStateWork

@[expose] public section

/-! The first three actual stages: save original metadata, execute the
fixed physical GS program, and allocate U/W/WH/T while setting the ordinary
transpose ABI. The GS trace is produced here, rather than supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootSeedTriangularProgram NLARootSeedTriangularCache NLARootSeedTriangularState
  NLARootSeedTriangularViews NLARootSeedPhysicalGramVector

structure Result (n source output : ℕ) (initial final : MachineState) : Prop where
  cache : Cache initial final
  storage : Storage n output (output+2*(n*n)+4*n) final
  basis : Basis n output (matrixColumn n source initial.memory) final.memory
  transpose_input : NLAOrdinaryRectangularTransposeData.Inputs n n output (output+2*(n*n)+4*n) final
  frame : Frame output (output+10*(n*n)+4*n) initial final

theorem prefix_correct (n source output : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hn : initial.indices 0=n)
    (hs : initial.indices 91060=source) (ho : initial.indices 91070=output)
    (hSpan : source+2*(n*n) ≤ output)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory)) :
    ∃ ticks final,ChainExecution [program saveAssignments,
        NLARootSeedPhysicalGramProgram.gramProgram,program storageAssignments] initial ticks final ∧
      ticks ≤ 650*(n+1)^3 ∧ Result n source output initial final := by
  let saved := run saveAssignments initial
  let gsInput := {saved with pc:=0}
  have hSame : {initial with pc:=0}=initial := by cases initial;simp_all
  have hSave := program_correct saveAssignments initial hpc
  have hSaveExec : execute (program saveAssignments) 26 {initial with pc:=0}=some saved := by
    simpa only [hSame,(assignment_lengths).1] using hSave.1
  have hSavedCache : Cache initial saved := save_cache initial
  have hInputMemory : gsInput.memory=initial.memory := run_memory saveAssignments initial
  have hSavedCount : gsInput.indices 0=n := (save_low_frame initial 0 (by decide)).trans hn
  have hSavedSource : gsInput.indices 91060=source := (save_low_frame initial 91060 (by decide)).trans hs
  have hSavedOutput : gsInput.indices 91070=output := (save_low_frame initial 91070 (by decide)).trans ho
  have hfInput : LinearIndependent ℂ (matrixColumn n source gsInput.memory) := by
    rw [hInputMemory];exact hf
  obtain ⟨gsTicks,gsFinal,heGS,hhGS,hpcGS,hClockGS,hGS⟩ :=
    NLARootSeedPhysicalGramRoot.gramProgram_correct n source output gsInput rfl
      hSavedCount hSavedSource hSavedOutput hSpan hfInput
  have hCacheGS : Cache initial gsFinal := by
    apply NLARootSeedTriangularState.Cache.protected_transfer hSavedCache
    intro i hi
    exact hGS.indices i (by unfold ProtectedIndex at hi;omega)
      (by unfold ProtectedIndex at hi;omega) (by unfold ProtectedIndex at hi;omega)
      (by unfold ProtectedIndex at hi;omega)
  have hBasisGS : Basis n output (matrixColumn n source initial.memory) gsFinal.memory := by
    simpa only [hInputMemory] using basis_of_gs n source output gsInput gsFinal hGS
  let storageInput := {gsFinal with pc:=0}
  let final := run storageAssignments storageInput
  have hStorage := program_correct storageAssignments storageInput rfl
  have hStorageExec : execute (program storageAssignments) 12 {gsFinal with pc:=0}=some final := by
    simpa only [(assignment_lengths).2.1] using hStorage.1
  have hCacheInput : Cache initial storageInput := hCacheGS.transfer (fun _ _ => rfl)
  have hCacheFinal : Cache initial final := setters_preserve_cache hCacheInput storageAssignments (by simp)
  have hCountInput : storageInput.indices 94200=n := hCacheInput.count.trans hn
  have hStorageValues := storage_values storageInput n hCountInput hCacheInput.zero hCacheInput.two
  have hFront : storageInput.indices 91062=output+2*(n*n)+4*n := by
    have hh := hGS.frontier_pointer
    change gsFinal.indices 91062=output+2*(n*n)+4*n
    omega
  have hLayout : Storage n output (output+2*(n*n)+4*n) final :=
    storage_state n output (output+2*(n*n)+4*n) storageInput hCountInput hCacheInput.zero
      hCacheInput.two hGS.output_pointer hFront
  have hBasisFinal : Basis n output (matrixColumn n source initial.memory) final.memory := by
    have hm : final.memory=gsFinal.memory := run_memory storageAssignments storageInput
    rw [hm];exact hBasisGS
  have hInputs : NLAOrdinaryRectangularTransposeData.Inputs n n output (output+2*(n*n)+4*n) final := by
    rcases hStorageValues with ⟨_,_,_,_,_,_,h1,h2,h3,h4⟩
    exact ⟨h1,h2,h3.trans hGS.output_pointer,h4.trans hFront⟩
  have hFrameSave : Frame output (output+10*(n*n)+4*n) initial saved :=
    ssa_frame _ _ saveAssignments initial (by simp)
  have hFrameGS : Frame output (output+10*(n*n)+4*n) saved gsFinal := by
    have hg : Frame output (output+10*(n*n)+4*n) gsInput gsFinal := by
      apply Frame.of_kernel (start:=output) (finish:=output+2*(n*n)+2*n+2*n) (by omega) (by omega)
        hGS.memory
      · intro i hi
        exact hGS.indices i hi.1 hi.2.1 hi.2.2.2.1 hi.2.2.2.2.1
      · exact hGS.reals
    exact ⟨hg.memory,hg.indices,hg.reals⟩
  have hFrameStorage : Frame output (output+10*(n*n)+4*n) gsFinal final := by
    have hh := ssa_frame output (output+10*(n*n)+4*n) storageAssignments storageInput (by simp)
    exact ⟨hh.memory,hh.indices,hh.reals⟩
  refine ⟨26+1+(gsTicks+1+(12+1+0)),final,?_,?_,
    ⟨hCacheFinal,hLayout,hBasisFinal,hInputs,hFrameSave.trans (hFrameGS.trans hFrameStorage)⟩⟩
  · exact .cons _ _ initial saved final 26 _ hSaveExec hSave.2.1
      (.cons _ _ saved gsFinal final gsTicks _ heGS hhGS
        (.cons _ [] gsFinal final final 12 0 hStorageExec hStorage.2.1 (.nil final)))
  · have hp : 0 < (n+1)^3 := pow_pos (by omega) 3
    omega

end NLARootSeedTriangularPrefix
end

module

public import SpectralRegularisation.Implementation.RootSeedTriangularPrefixWork

@[expose] public section

/-! Actual ordinary transpose writes U, and actual conjugate transpose
writes Uᴴ into the future W table. Both preserve the earlier GS columns. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularTranspose
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix
  NLAMatrixMemoryRefinement NLARootSeedTriangularProgram NLARootSeedTriangularCache
  NLARootSeedTriangularState NLARootSeedTriangularViews NLARootSeedPhysicalGramVector
  NLARootSeedGramMatrices
open scoped ComplexConjugate

structure Result (n source output : ℕ) (initial final : MachineState) : Prop where
  cache : Cache initial final
  storage : Storage n output (output+2*(n*n)+4*n) final
  basis : Basis n output (matrixColumn n source initial.memory) final.memory
  unitary : readMatrix final.memory (output+2*(n*n)+4*n) n=columns (outputColumn n output final.memory)
  conjugate : readMatrix final.memory (output+4*(n*n)+4*n) n=(columns (outputColumn n output final.memory))ᴴ
  frame : Frame output (output+10*(n*n)+4*n) initial final

theorem transpose_correct (n source output : ℕ) (initial input : MachineState)
    (hn : initial.indices 0=n) (h : NLARootSeedTriangularPrefix.Result n source output initial input) :
    ∃ ticks final,ChainExecution [NLAOrdinaryRectangularTransposeProgram.transposeProgram,
        program conjugateAssignments,NLAMatrixConjugateTranspose.transposeProgram] input ticks final ∧
      ticks ≤ 100*(n+1)^3 ∧ Result n source output initial final := by
  let base := output+2*(n*n)+4*n
  let transposeInput := {input with pc:=0}
  have hSeparate : NLAOrdinaryRectangularTransposeData.Separated n n output base := by
    right
    dsimp [base]
    nlinarith
  have hTransposeInput : NLAOrdinaryRectangularTransposeData.Inputs n n output base transposeInput :=
    ⟨h.transpose_input.rowCount,h.transpose_input.columnCount,h.transpose_input.sourceBase,h.transpose_input.outputBase⟩
  obtain ⟨transposeTicks,transposed,heTranspose,hhTranspose,hpcTranspose,hClockTranspose,
    _,_,_,_,hWords,hMemoryTranspose,hIndicesTranspose,hRealsTranspose⟩ :=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct n n output base hSeparate
      transposeInput rfl hTransposeInput
  have hProtectedTranspose : ∀ i,ProtectedIndex i → transposed.indices i=input.indices i := by
    intro i hi
    exact hIndicesTranspose i (by unfold ProtectedIndex at hi;omega)
  have hCacheTranspose := NLARootSeedTriangularState.Cache.protected_transfer h.cache hProtectedTranspose
  have hStorageTranspose := h.storage.transfer hProtectedTranspose
  have hSpan : output+2*(n*n) ≤ base := by dsimp [base];omega
  have hColumnsTranspose : outputColumn n output transposed.memory=outputColumn n output input.memory := by
    funext i
    exact output_column_prefix_eq n output base transposed.memory input.memory hSpan
      (fun a ha => hMemoryTranspose a (Or.inl ha)) i
  have hBasisTranspose := h.basis.prefix_transfer hSpan (fun a ha => hMemoryTranspose a (Or.inl ha))
  have hUnitaryTranspose : readMatrix transposed.memory base n=columns (outputColumn n output transposed.memory) := by
    rw [hColumnsTranspose]
    exact transpose_words_matrix n output base input.memory transposed.memory hWords
  have hFrameTranspose : Frame output (output+10*(n*n)+4*n) input transposed := by
    have hf : Frame output (output+10*(n*n)+4*n) transposeInput transposed := by
      apply Frame.of_kernel (start:=base) (finish:=base+2*n*n) (by dsimp [base];omega)
        (by dsimp [base];nlinarith) hMemoryTranspose
      · intro i hi
        exact hIndicesTranspose i (by unfold StableIndex at hi;omega)
      · intro i hi
        exact hRealsTranspose i (by omega)
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  let conjugateInput := run conjugateAssignments {transposed with pc:=0}
  have hSetup := program_correct conjugateAssignments {transposed with pc:=0} rfl
  have hSetupExec : execute (program conjugateAssignments) 3 {transposed with pc:=0}=some conjugateInput := by
    simpa only [(assignment_lengths).2.2.1] using hSetup.1
  have hCacheReset : Cache initial {transposed with pc:=0} := hCacheTranspose.transfer (fun _ _ => rfl)
  have hCachePrepared : Cache initial conjugateInput :=
    NLARootSeedTriangularState.Cache.protected_transfer hCacheReset
      (setters_protected conjugateAssignments (by simp) {transposed with pc:=0})
  have hStoragePrepared : Storage n output base conjugateInput :=
    (hStorageTranspose.pc_transfer 0).transfer
      (setters_protected conjugateAssignments (by simp) {transposed with pc:=0})
  have hInputMemory : conjugateInput.memory=transposed.memory := run_memory conjugateAssignments {transposed with pc:=0}
  have hPreparedValues := conjugate_values hCacheReset hn
    (hStorageTranspose.pc_transfer 0)
  obtain ⟨final,heConjugate,hhConjugate,hpcFinal,hConjugate,hMemoryConjugate,hIndicesConjugate,hRealsConjugate⟩ :=
    NLAMatrixConjugateTranspose.transposeProgram_correct n base (base+2*(n*n))
      {conjugateInput with pc:=0} rfl hPreparedValues.1 hPreparedValues.2.1 hPreparedValues.2.2 (Or.inl (by omega))
  have hProtectedConjugate : ∀ i,ProtectedIndex i → final.indices i=conjugateInput.indices i := by
    intro i hi
    exact hIndicesConjugate i (by unfold ProtectedIndex at hi;omega) (by unfold ProtectedIndex at hi;omega)
  have hCacheFinal := NLARootSeedTriangularState.Cache.protected_transfer hCachePrepared hProtectedConjugate
  have hStorageFinal := hStoragePrepared.transfer hProtectedConjugate
  have hColumnsFinal : outputColumn n output final.memory=outputColumn n output transposed.memory := by
    funext i
    calc
      outputColumn n output final.memory i=outputColumn n output conjugateInput.memory i :=
        output_column_prefix_eq n output (base+2*(n*n)) final.memory conjugateInput.memory
          (by omega) (fun a ha => hMemoryConjugate a (Or.inl ha)) i
      _=outputColumn n output transposed.memory i := by rw [hInputMemory]
  have hBasisFinal : Basis n output (matrixColumn n source initial.memory) final.memory := by
    have hp := hBasisTranspose.prefix_transfer (by omega : output+2*(n*n) ≤ base+2*(n*n))
      (fun a ha => (hMemoryConjugate a (Or.inl ha)).trans (congrFun hInputMemory a))
    exact hp
  have hUnitaryFinal : readMatrix final.memory base n=columns (outputColumn n output final.memory) := by
    rw [hColumnsFinal]
    calc
      readMatrix final.memory base n=readMatrix conjugateInput.memory base n :=
        readMatrix_prefix_eq n base (base+2*(n*n)) final.memory conjugateInput.memory (by omega)
          (fun a ha => hMemoryConjugate a (Or.inl ha))
      _=readMatrix transposed.memory base n := by rw [hInputMemory]
      _=columns (outputColumn n output transposed.memory) := hUnitaryTranspose
  have hConjugateFinal : readMatrix final.memory (base+2*(n*n)) n=(columns (outputColumn n output final.memory))ᴴ := by
    rw [hConjugate,hInputMemory,hUnitaryTranspose,hColumnsFinal]
  have hFrameSetup : Frame output (output+10*(n*n)+4*n) transposed conjugateInput := by
    have hh := ssa_frame output (output+10*(n*n)+4*n) conjugateAssignments {transposed with pc:=0} (by simp)
    exact ⟨hh.memory,hh.indices,hh.reals⟩
  have hFrameConjugate : Frame output (output+10*(n*n)+4*n) conjugateInput final := by
    have hf : Frame output (output+10*(n*n)+4*n) {conjugateInput with pc:=0} final := by
      apply Frame.of_kernel (start:=base+2*(n*n)) (finish:=(base+2*(n*n))+2*(n*n))
        (by dsimp [base];omega) (by dsimp [base];omega) hMemoryConjugate
      · intro i hi
        exact hIndicesConjugate i (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      · intro i hi
        exact hRealsConjugate i (by omega)
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  refine ⟨transposeTicks+1+(3+1+((13*n*n+7*n+7)+1+0)),final,?_,?_,?_⟩
  · exact .cons _ _ input transposed final transposeTicks _ heTranspose hhTranspose
      (.cons _ _ transposed conjugateInput final 3 _ hSetupExec hSetup.2.1
        (.cons _ [] conjugateInput final final (13*n*n+7*n+7) 0 heConjugate hhConjugate (.nil final)))
  · dsimp [NLAOrdinaryRectangularTransposeProgram.transposeClock] at hClockTranspose
    nlinarith
  · refine ⟨hCacheFinal,hStorageFinal,hBasisFinal,hUnitaryFinal,?_,
      h.frame.trans (hFrameTranspose.trans (hFrameSetup.trans hFrameConjugate))⟩
    convert hConjugateFinal using 1 <;> dsimp [base] <;> congr 1 <;> ring

end NLARootSeedTriangularTranspose
end

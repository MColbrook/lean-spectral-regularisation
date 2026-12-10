module

public import SpectralRegularisation.Implementation.RootSeedTriangularTransposeWork

@[expose] public section

/-! The actual row-norm program and guarded scalar divisions turn the
stored Uᴴ table into W. Positivity follows from the earlier computed GS
window; it is not an additional hypothesis of this stage. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularDual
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
  dual : readMatrix final.memory (output+4*(n*n)+4*n) n=NLARootSeedGramMatrices.dual (outputColumn n output final.memory)
  frame : Frame output (output+10*(n*n)+4*n) initial final

theorem dual_correct (n source output : ℕ) (initial input : MachineState)
    (hn : initial.indices 0=n) (h : NLARootSeedTriangularTranspose.Result n source output initial input) :
    ∃ ticks final,ChainExecution [program rowsAssignments,
        NLARootSeedDualRowsProgram.dualRowsProgram] input ticks final ∧
      ticks ≤ 100*(n+1)^3 ∧ Result n source output initial final := by
  let base := output+2*(n*n)+4*n
  let destination := base+2*(n*n)
  let prepared := run rowsAssignments {input with pc:=0}
  have hSetup := program_correct rowsAssignments {input with pc:=0} rfl
  have hSetupExec : execute (program rowsAssignments) 3 {input with pc:=0}=some prepared := by
    simpa only [(assignment_lengths).2.2.2.1] using hSetup.1
  have hProtectedSetup := setters_protected rowsAssignments (by simp) {input with pc:=0}
  have hCacheReset : Cache initial {input with pc:=0} := h.cache.transfer (fun _ _ => rfl)
  have hCachePrepared : Cache initial prepared :=
    NLARootSeedTriangularState.Cache.protected_transfer hCacheReset hProtectedSetup
  have hStoragePrepared : Storage n output base prepared := (h.storage.pc_transfer 0).transfer hProtectedSetup
  have hInputMemory : prepared.memory=input.memory := run_memory rowsAssignments {input with pc:=0}
  have hPreparedValues := rows_values hCacheReset hn (h.storage.pc_transfer 0)
  have hPositive : ∀ j,j<n → 0 < NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) prepared.memory := by
    rw [hInputMemory]
    exact h.basis.row_positive
  obtain ⟨final,he,hh,hpcFinal,hRows⟩ :=
    NLARootSeedDualRowsRoot.dualRowsProgram_correct n output destination {prepared with pc:=0} rfl
      hPreparedValues.1 hPreparedValues.2.1 hPreparedValues.2.2
      (by dsimp [destination,base];omega) hPositive
  have hProtectedRows : ∀ i,ProtectedIndex i → final.indices i=prepared.indices i := by
    intro i hi
    exact hRows.indices i (by unfold ProtectedIndex at hi;omega) (by unfold ProtectedIndex at hi;omega)
  have hCacheFinal := NLARootSeedTriangularState.Cache.protected_transfer hCachePrepared hProtectedRows
  have hStorageFinal := hStoragePrepared.transfer hProtectedRows
  have hColumnsFinal : outputColumn n output final.memory=outputColumn n output input.memory := by
    funext i
    calc
      outputColumn n output final.memory i=outputColumn n output prepared.memory i :=
        output_column_prefix_eq n output destination final.memory prepared.memory
          (by dsimp [destination,base];omega) (fun a ha => hRows.memory a (Or.inl ha)) i
      _=outputColumn n output input.memory i := by rw [hInputMemory]
  have hBasisFinal : Basis n output (matrixColumn n source initial.memory) final.memory := by
    exact h.basis.prefix_transfer (by dsimp [destination,base];omega : output+2*(n*n) ≤ destination)
      (fun a ha => (hRows.memory a (Or.inl ha)).trans (congrFun hInputMemory a))
  have hUnitaryFinal : readMatrix final.memory base n=columns (outputColumn n output final.memory) := by
    rw [hColumnsFinal]
    calc
      readMatrix final.memory base n=readMatrix prepared.memory base n :=
        readMatrix_prefix_eq n base destination final.memory prepared.memory
          (by dsimp [destination];omega) (fun a ha => hRows.memory a (Or.inl ha))
      _=readMatrix input.memory base n := by rw [hInputMemory]
      _=columns (outputColumn n output input.memory) := h.unitary
  have hConjugateInput : readMatrix prepared.memory destination n=(columns (outputColumn n output prepared.memory))ᴴ := by
    rw [hInputMemory]
    convert h.conjugate using 1 <;> dsimp [destination,base] <;> congr 1 <;> ring
  have hDualFinal : readMatrix final.memory destination n=NLARootSeedGramMatrices.dual (outputColumn n output final.memory) := by
    have hd := NLARootSeedDualRowsMeaning.row_scaled_dual n output destination {prepared with pc:=0} final hRows hConjugateInput
    rw [hInputMemory] at hd
    rw [hColumnsFinal]
    exact hd
  have hFrameSetup : Frame output (output+10*(n*n)+4*n) input prepared := by
    have hf := ssa_frame output (output+10*(n*n)+4*n) rowsAssignments {input with pc:=0} (by simp)
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  have hFrameRows : Frame output (output+10*(n*n)+4*n) prepared final := by
    have hf : Frame output (output+10*(n*n)+4*n) {prepared with pc:=0} final := by
      apply Frame.of_kernel (start:=destination) (finish:=destination+2*(n*n))
        (by dsimp [destination,base];omega) (by dsimp [destination,base];omega)
        (by simpa only [Nat.mul_assoc] using hRows.memory)
      · intro i hi
        exact hRows.indices i hi.1 (by unfold StableIndex at hi;omega)
      · intro i hi
        exact hRows.reals i (by omega)
    exact ⟨hf.memory,hf.indices,hf.reals⟩
  refine ⟨3+1+((n*(28*n+30)+7)+1+0),final,?_,?_,?_⟩
  · exact .cons _ _ input prepared final 3 _ hSetupExec hSetup.2.1
      (.cons _ [] prepared final final (n*(28*n+30)+7) 0 he hh (.nil final))
  · nlinarith
  · refine ⟨hCacheFinal,hStorageFinal,hBasisFinal,hUnitaryFinal,?_,h.frame.trans (hFrameSetup.trans hFrameRows)⟩
    convert hDualFinal using 1 <;> dsimp [destination,base] <;> congr 1 <;> ring

end NLARootSeedTriangularDual
end

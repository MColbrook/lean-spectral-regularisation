module

public import SpectralRegularisation.Implementation.RootSeedTriangularRestoreWork

@[expose] public section

/-! One fixed program executes physical GS, U, W and T from actual F/H
words. Every trace, positive norm and matrix value is constructed here.
No eigenvector premise is needed merely to execute this constructor. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedTriangularProgram NLARootSeedTriangularRestore NLARootSeedPhysicalGramVector
  NLARootSeedTriangularJoin

theorem triangularProgram_correct (n source output : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hn : initial.indices 0=n)
    (hs : initial.indices 91060=source) (ho : initial.indices 91070=output)
    (hSpan : source+2*(n*n) ≤ output) (hHSpan : initial.indices 34+2*(n*n) ≤ output)
    (hFrontier : initial.indices 31 ≤ output)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory)) :
    ∃ ticks final,execute triangularProgram ticks initial=some final ∧ Halted triangularProgram final ∧
      final.pc=size ∧ ticks ≤ 1000*(n+1)^3 ∧ Result n source output initial final := by
  obtain ⟨ticks1,state1,hTrace1,hClock1,h1⟩ :=
    NLARootSeedTriangularPrefix.prefix_correct n source output initial hpc hn hs ho hSpan hf
  obtain ⟨ticks2,state2,hTrace2,hClock2,h2⟩ :=
    NLARootSeedTriangularTranspose.transpose_correct n source output initial state1 hn h1
  obtain ⟨ticks3,state3,hTrace3,hClock3,h3⟩ :=
    NLARootSeedTriangularDual.dual_correct n source output initial state2 hn h2
  obtain ⟨ticks4,state4,hTrace4,hClock4,h4⟩ :=
    NLARootSeedTriangularProducts.products_correct n source output initial state3 hn hHSpan h3
  obtain ⟨state5,hTrace5,h5⟩ := restore_correct n source output initial state4 hn hFrontier h4
  have h45 := chain_append hTrace4 _ state5 28 hTrace5
  have h345 := chain_append hTrace3 _ state5 (ticks4+28) h45
  have h2345 := chain_append hTrace2 _ state5 (ticks3+(ticks4+28)) h345
  have hAll := chain_append hTrace1 _ state5 (ticks2+(ticks3+(ticks4+28))) h2345
  have hTrace : ChainExecution sources initial (ticks1+(ticks2+(ticks3+(ticks4+28)))) state5 := by
    exact hAll
  have he := chain_executes hTrace hpc
  let final := {state5 with pc:=size}
  have hResult : Result n source output initial final := by
    exact ⟨h5.dimension,h5.unitary_pointer,h5.dual_pointer,h5.triangular_pointer,h5.frontier_pointer,
      h5.live_frontier,h5.frontier_advance,h5.precision,h5.metadata,h5.basis,h5.unitary,h5.dual,
      h5.triangular,⟨h5.frame.memory,h5.frame.indices,h5.frame.reals⟩⟩
  refine ⟨ticks1+(ticks2+(ticks3+(ticks4+28))),final,he,program_halted final rfl,rfl,?_,hResult⟩
  have hp : 0 < (n+1)^3 := pow_pos (by omega) 3
  omega

end NLARootSeedTriangularRoot
end

module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramCacheWork

@[expose] public section

/-! One fixed actual cubic-time physical Gram--Schmidt program.
The input is an ordinary row-major complex matrix in real-word memory.
Linear independence is explicit; all projections, positive scalars and
normalizations are produced by the program. The output stores columns
as contiguous rows of the transposed matrix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPhysicalGramProgram NLARootSeedPhysicalGramState
  NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector
  NLARootSeedGramSchmidt NLARootSeedPhysicalGramCache

structure Result (n source output : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0 = n
  output_pointer : final.indices 91061 = output
  frontier_pointer : final.indices 91062 = output+2*(n*n)+2*n+2*n
  precision : final.indices 4500 = initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 31 → final.indices i = initial.indices i
  basis : ∃ c : Fin n → ℂ,(∀ i,c i ≠ 0) ∧
    ∀ i : Fin n,outputColumn n output final.memory i =
      scaledGram (matrixColumn n source initial.memory) c i
  squared_window : ∀ i : Fin n,(127/128:ℝ) ≤ ‖outputColumn n output final.memory i‖^2 ∧
    ‖outputColumn n output final.memory i‖^2 ≤ 1
  memory : ∀ a,a < output ∨ output+2*(n*n)+2*n+2*n ≤ a → final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 92000 ∨ 93000 ≤ i) → i ≠ 91061 → i ≠ 91062 →
    final.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i = initial.registers i

theorem gramProgram_correct (n source output : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hn : initial.indices 0 = n)
    (hs : initial.indices 91060 = source) (ho : initial.indices 91070 = output)
    (hSpan : source+2*(n*n) ≤ output)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory)) :
    ∃ ticks final,execute gramProgram ticks initial = some final ∧ Halted gramProgram final ∧
      final.pc = address 14 ∧ ticks ≤ 600*(n+1)^3 ∧ Result n source output initial final := by
  let saved := run saveAssignments initial
  let prepared := callResult 0 1 saved
  have hSame : {initial with pc:=0} = initial := by
    cases initial
    simp_all
  have hSave := program_correct saveAssignments initial hpc
  have hs0 : execute (program saveAssignments) 32 {initial with pc:=0} = some saved := by
    simpa only [hSame,save_length] using hSave.1
  have hSaveRun : execute gramProgram 33 initial = some prepared :=
    execute_call 0 1 (program saveAssignments) (by decide) rfl initial saved
      (by simpa [address] using hpc) 32 hs0 hSave.2.1
  have hpSaved := save_parameters n source output initial hn hs ho hSpan
  rcases save_values initial with ⟨h0,h1,h2,h3,h4,h5,h7,h10,h90,h91,h92⟩
  have hInit := NLARootSeedPhysicalGramOuterData.initialized_invariant n source output
    (output+2*(n*n)) (output+2*(n*n)+2*n) (output+2*(n*n)+2*n+2*n) saved hpSaved h10
  have hMemorySaved : saved.memory = initial.memory := run_memory saveAssignments initial
  have hfSaved : LinearIndependent ℂ (matrixColumn n source saved.memory) := by
    rw [hMemorySaved]
    exact hf
  rcases NLARootSeedPhysicalGramOuterLoop.loop_remaining n 0 n source output
      (output+2*(n*n)) (output+2*(n*n)+2*n) (output+2*(n*n)+2*n+2*n)
      (matrixColumn n source saved.memory) (fun _ => 1) saved prepared hfSaved hInit (by omega) with
    ⟨ticks,terminal,scales,he,hpct,hClock,hLoop⟩
  let restored := run restoreAssignments {terminal with pc:=0}
  let final := callResult 13 14 restored
  have hRestore := program_correct restoreAssignments {terminal with pc:=0} rfl
  have heRestore : execute gramProgram 22 terminal = some final :=
    execute_call 13 14 (program restoreAssignments) (by decide) rfl terminal restored hpct 21
      (by simpa only [restore_length] using hRestore.1) hRestore.2.1
  have hFront := (restore_values {terminal with pc:=0} hLoop.zero).2.2
  have hMetadata := restored_metadata initial {terminal with pc:=0} hLoop.indices hLoop.zero
  have hFinalMemory : final.memory = terminal.memory := by
    exact run_memory restoreAssignments {terminal with pc:=0}
  have hFinalReals : final.registers = terminal.registers := by
    exact run_reals restoreAssignments {terminal with pc:=0}
  have hCols : ∀ i : Fin n,outputColumn n output final.memory i =
      scaledGram (matrixColumn n source initial.memory) scales i := by
    intro i
    rw [hFinalMemory]
    simpa only [hMemorySaved] using hLoop.columns i
  have hAll1 := NLAScalarTrialSelector.execute_trans gramProgram 33 ticks initial prepared terminal hSaveRun he
  have hAll := NLAScalarTrialSelector.execute_trans gramProgram (33+ticks) 22 initial terminal final hAll1 heRestore
  refine ⟨33+ticks+22,final,hAll,program_halted final rfl,rfl,?_,?_⟩
  · have hb := NLARootSeedPhysicalGramOuterLoop.totalClock_bound n
    have hc : ticks ≤ NLARootSeedPhysicalGramOuterLoop.roundClock n*n+1 := hClock
    omega
  · refine ⟨hMetadata.1.trans hn,?_,?_,hMetadata.2.1,hMetadata.2.2,
      ⟨scales,hLoop.nonzero,hCols⟩,?_,?_,?_,?_⟩
    · exact hFront.1.trans hLoop.outputWord
    · exact hFront.2.trans hLoop.frontierWord
    · intro i
      rw [hCols i]
      simpa only [hMemorySaved] using hLoop.squared_window i
    · intro a ha
      rw [hFinalMemory,hLoop.memory a ha,hMemorySaved]
    · intro i hi hout h61 h62
      exact restored_high_frame initial {terminal with pc:=0} hLoop.indices i hi hout h61 h62
    · intro i hi
      rw [hFinalReals,hLoop.reals i hi]
      exact congrFun (run_reals saveAssignments initial) i

end NLARootSeedPhysicalGramRoot
end

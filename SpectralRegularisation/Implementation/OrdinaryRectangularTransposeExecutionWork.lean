module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeLoopWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeSetup
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeCache NLAOrdinaryRectangularTransposeLoop

theorem complexWord_shift (memory : ℕ → ℝ) (base a i : ℕ) :
    complexWord memory (base+2*a) i=complexWord memory base (a+i) := by
  apply Complex.ext <;> dsimp [complexWord]
  all_goals congr 1 <;> ring

/-- Ordinary transpose, including empty dimensions, with work proportional
to the number of stored words and outer columns. No square padding. -/
theorem transposeProgram_correct (rows cols source output : ℕ) (hSeparate : Separated rows cols source output)
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs rows cols source output s) :
    ∃ ticks final,execute transposeProgram ticks s=some final ∧ Halted transposeProgram final ∧
      final.pc=address 6 ∧ ticks≤transposeClock rows cols ∧ final.indices 0=rows ∧ final.indices 1=cols ∧
      final.indices 16=output ∧ final.indices 17=output+2*rows*cols ∧
      (∀ c<cols,∀ i<rows,complexWord final.memory output (rows*c+i)=complexWord s.memory source (cols*i+c)) ∧
      (∀ x,(x<output ∨ output+2*rows*cols≤x) → final.memory x=s.memory x) ∧
      (∀ r,3260≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let ready := prepared 0 1 initialAssignments s
  have hInit : execute transposeProgram (initialAssignments.length+1) s=some ready :=
    setup_execution 0 1 initialAssignments (by decide) rfl s (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hReadyInv := initial_invariant rows cols source output s hInput
  obtain ⟨tl,done,hLoop,hDonePc,hDoneInv,hLoopClock⟩ :=
    iterate rows cols source output hSeparate s cols 0 (by omega) ready rfl hReadyInv
  let guarded := guardState done
  have hGuardPc : guarded.pc=address 5 := by
    simp only [guarded,guardState,hDoneInv.counter,hDoneInv.columnCount,lt_self_iff_false,ite_false]
  let final := prepared 5 6 returnAssignments guarded
  have hReturn : execute transposeProgram (returnAssignments.length+1) guarded=some final :=
    setup_execution 5 6 returnAssignments (by decide) rfl guarded hGuardPc
  obtain ⟨hRows,hCols,hOutput,hEnd⟩ := return_values {guarded with pc := 0}
  have hMemory : final.memory=done.memory := prepared_memory _ _ _ _
  have hTrace : execute transposeProgram (initialAssignments.length+1+tl+1+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,hInit,Option.bind_some,hLoop,Option.bind_some,
      guard_execute done hDonePc,Option.bind_some,hReturn]
  refine ⟨_,final,hTrace,root_halted final rfl,rfl,?_,hRows.trans hDoneInv.rowCount,
    hCols.trans hDoneInv.columnCount,hOutput.trans hDoneInv.outputBase,hEnd.trans hDoneInv.currentOutput,
    ?_,?_,?_,?_⟩
  · unfold transposeClock
    simp only [initialAssignments,returnAssignments,List.length_cons,List.length_nil]
    omega
  · intro c hc i hi
    have hRow : complexWord done.memory (rowOutput rows output c) i=
        complexWord done.memory output (rows*c+i) := by
      simpa only [rowOutput,Nat.mul_assoc] using complexWord_shift done.memory output (rows*c) i
    rw [hMemory,←hRow,hDoneInv.written c hc i hi]
    exact (complexWord_shift s.memory source c (cols*i)).trans
      (congrArg (complexWord s.memory source) (Nat.add_comm c (cols*i)))
  · intro x hx
    rw [hMemory]
    exact hDoneInv.memoryFrame x hx
  · intro r hr
    exact (prepared_index _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans (hDoneInv.indexFrame r hr)
  · intro r hr
    exact (congrFun (prepared_registers 5 6 returnAssignments guarded) r).trans (hDoneInv.realFrame r hr)

theorem transposeClock_le_linear (rows cols : ℕ) : transposeClock rows cols≤21*(rows*cols+cols+1) := by
  unfold transposeClock
  nlinarith

end NLAOrdinaryRectangularTransposeExecution

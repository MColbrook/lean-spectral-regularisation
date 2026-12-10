module

public import SpectralRegularisation.Implementation.StructuredInverseDFSReturnProgramWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSReturnTrace
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnProgram

theorem Controls.transfer_core (N n w base stage cursor depth : ℕ) {s t : MachineState}
    (h : Controls N n w base stage cursor depth s)
    (hi : ∀ i, 6000 ≤ i → i ≤ 6012 → t.indices i=s.indices i) : Controls N n w base stage cursor depth t := by
  exact ⟨CoreInputs.transfer N n w base h.toCoreInputs hi,
    (hi 6001 (by decide) (by decide)).trans h.stage_eq,
    (hi 6005 (by decide) (by decide)).trans h.cursor_eq,
    (hi 6006 (by decide) (by decide)).trans h.depth_eq,
    (hi 6011 (by decide) (by decide)).trans h.one⟩

/-- Pop only relative natural metadata, recover the parent base by charged
subtraction of the recomputed local span, then rebuild all absolute caches.
No absolute address is serialized or decoded. -/
theorem return_trace (N n w base stage cursor depth : ℕ) (s : MachineState)
    (h : ReturnInputs w (NLAStructuredInverseDFSLayout.childBase N n w base) cursor depth s)
    (hWords : ∀ i < 3, s.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ)) :
    ∃ ticks final, ChainExecution returnSources s ticks final ∧
      ticks ≤ 11*NLANaturalStackFrames.decodeWork [N,stage,n]+131 ∧
      Controls N n w base stage cursor depth final ∧ CacheValues N n w base final ∧
      final.indices 6007=NLAStructuredInverseDFSLayout.childBase N n w base ∧ final.memory=s.memory ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i=s.registers i) := by
  let ready := run popArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct popArguments {s with pc:=0} rfl
  obtain ⟨hCursorReady,hChildReady,hiReady⟩ := pop_arguments_values w
    (NLAStructuredInverseDFSLayout.childBase N n w base) cursor depth s h
  obtain ⟨ticks,popped,hePop,hhPop,htPop,hpPop,hCursorPop,hmPop,hValuesPop,hiPop,hrPop⟩ :=
    NLANaturalStackFrames.popProgram_correct 3 cursor [N,stage,n] {ready with pc:=0}
      rfl rfl hCursorReady (by intro i hi;exact (congrFun (run_memory popArguments {s with pc:=0}) _).trans (hWords i hi))
  have hiOriginal (i : ℕ) (hlo : 6000 ≤ i) (hne : i≠6007) : popped.indices i=s.indices i :=
    (hiPop i (by omega)).trans (hiReady i hne hlo)
  have hChildPop : popped.indices 6007=NLAStructuredInverseDFSLayout.childBase N n w base :=
    (hiPop 6007 (by decide)).trans hChildReady
  let restored := run restoreArguments {popped with pc:=0}
  obtain ⟨heRestore,hhRestore,hpRestore⟩ := program_correct restoreArguments {popped with pc:=0} rfl
  have hWidth : popped.indices 6004=w := (hiOriginal 6004 (by decide) (by decide)).trans h.width
  have hDepth : popped.indices 6006=depth+1 := (hiOriginal 6006 (by decide) (by decide)).trans h.depth_eq
  have hZero : popped.indices 6010=0 := (hiOriginal 6010 (by decide) (by decide)).trans h.zero
  have hOne : popped.indices 6011=1 := (hiOriginal 6011 (by decide) (by decide)).trans h.one
  have hTwo : popped.indices 6012=2 := (hiOriginal 6012 (by decide) (by decide)).trans h.two
  have hN : popped.indices 8=N := by simpa using hValuesPop 0 (by decide)
  have hStage : popped.indices 9=stage := by simpa using hValuesPop 1 (by decide)
  have hn : popped.indices 10=n := by simpa using hValuesPop 2 (by decide)
  obtain ⟨hRestored,hChildRestored⟩ := restore_arguments_values N n w
    (NLAStructuredInverseDFSLayout.childBase N n w base) stage cursor depth popped
    hWidth hDepth hZero hOne hTwo hCursorPop hN hStage hn hChildPop
  obtain ⟨relative,heRelative,hCacheRelative,hmRelative,hrRelative,hiCoreRelative,hiRelative⟩ :=
    layout_trace N n w 0 restored hRestored.dimension hRestored.half hRestored.width hRestored.base_eq hRestored.zero hRestored.two
  have hRelative : Controls N n w 0 stage cursor depth relative :=
    Controls.transfer_core N n w 0 stage cursor depth hRestored hiCoreRelative
  have hChildRelative : relative.indices 6007=NLAStructuredInverseDFSLayout.childBase N n w base :=
    (hiCoreRelative 6007 (by decide) (by decide)).trans hChildRestored
  let recovered := run recoverArguments {relative with pc:=0}
  obtain ⟨heRecover,hhRecover,hpRecover⟩ := program_correct recoverArguments {relative with pc:=0} rfl
  have hRecovered := recover_arguments_values N n w base stage cursor depth relative hRelative hCacheRelative hChildRelative
  obtain ⟨final,heFinal,hCacheFinal,hmFinal,hrFinal,hiCoreFinal,hiFinal⟩ :=
    layout_trace N n w base recovered hRecovered.dimension hRecovered.half hRecovered.width hRecovered.base_eq hRecovered.zero hRecovered.two
  have hControls : Controls N n w base stage cursor depth final :=
    Controls.transfer_core N n w base stage cursor depth hRecovered hiCoreFinal
  have hTraceArgs := ChainExecution.cons (program popArguments) [] s ready ready 3 0 heArgs hhArgs (ChainExecution.nil ready)
  have hTracePop := ChainExecution.cons (NLANaturalStackFrames.popProgram 3) [] ready popped popped ticks 0 hePop hhPop (ChainExecution.nil popped)
  have hTraceRestore := ChainExecution.cons (program restoreArguments) [] popped restored restored 7 0 heRestore hhRestore (ChainExecution.nil restored)
  have hTraceRecover := ChainExecution.cons (program recoverArguments) [] relative recovered recovered 1 0 heRecover hhRecover (ChainExecution.nil recovered)
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append hTraceArgs hTracePop) hTraceRestore) heRelative) hTraceRecover) heFinal
  refine ⟨ticks+91,final,?_,by omega,hControls,hCacheFinal,?_,?_,?_,?_⟩
  · convert hAll using 1 <;> simp [returnSources,List.append_assoc] <;> omega
  · rw [hiCoreFinal 6007 (by decide) (by decide)]
    change (run recoverArguments {relative with pc:=0}).indices 6007=_
    simpa [recoverArguments,run,applyAssignment,value,destination] using hChildRelative
  · exact hmFinal.trans ((run_memory recoverArguments _).trans
      (hmRelative.trans ((run_memory restoreArguments _).trans (hmPop.trans (run_memory popArguments _)))))
  · intro i hlo
    apply (hiFinal i hlo).trans
    apply (run_index_outside recoverArguments {relative with pc:=0} i ?_).trans
    apply (hiRelative i hlo).trans
    apply (run_index_outside restoreArguments {popped with pc:=0} i ?_).trans
    exact hiOriginal i (by omega) (by omega)
    · simp [restoreArguments,destination];omega
    · simp [recoverArguments,destination];omega
  · intro i hlo
    exact (congrFun hrFinal i).trans ((congrFun (run_reals recoverArguments _) i).trans
      ((congrFun hrRelative i).trans ((congrFun (run_reals restoreArguments _) i).trans
        ((hrPop i hlo).trans (congrFun (run_reals popArguments _) i)))))

end NLAStructuredInverseDFSReturnTrace

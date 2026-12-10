module

public import SpectralRegularisation.Implementation.RootDerivativeReturnProgramWork

@[expose] public section

/-! Ordinary stack-memory endpoint for the fixed derivative return program.
The word decoder reads the sixteen natural words; the two precision words
are restored by actual reads. The caller's child-result words are retained
through the pop. This is the return endpoint, not a proof of the child solver. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeReturnExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootRecursiveFrames NLARootDerivativeReturnProgram NLAUniformMatrixScheduler

def returnClock (values : List ℕ) : ℕ := 11*NLANaturalStackFrames.decodeWork values+237

structure Restored (m b source arena top phase B d roots frontier : ℕ)
    (eta accuracy : ℝ) (initial final : MachineState) : Prop where
  parent_cache : ParentCache m b source arena top phase final
  degree_arg : final.indices 0=m
  bit_arg : final.indices 4500=b
  source_arg : final.indices 15=source
  precision_arg : final.indices 197=B
  stack_top : final.indices 5=top
  caller_phase : final.indices 33000=phase
  candidate_count : final.indices 18=d
  candidate_source : final.indices 19=roots
  frontier_word : final.indices 20=frontier
  query_arena : final.indices 17=frontier+4*d*(d+1)
  eta_word : final.registers 6000=eta
  accuracy_word : final.registers 6001=accuracy
  memory_frame : final.memory=initial.memory
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem returnProgram_correct
    (m b source arena top phase B d childSource childArena request base roots frontier : ℕ)
    (eta accuracy : ℝ) (initial : MachineState) (hpc : initial.pc=0)
    (hTop : initial.indices 5=base+18)
    (hWords : ∀ i < 16,initial.memory (base+i)=
      ((savedWords m b source arena top phase B d childSource childArena request).getD i 0:ℝ))
    (hEta : initial.memory (base+16)=eta) (hAccuracy : initial.memory (base+17)=accuracy)
    (hCount : initial.indices 18=d) (hRoots : initial.indices 19=roots)
    (hFront : initial.indices 20=frontier) :
    ∃ ticks final,execute returnProgram ticks initial=some final ∧
      Halted returnProgram final ∧ final.pc=returnSize ∧
      ticks ≤ returnClock (savedWords m b source arena top phase B d childSource childArena request) ∧
      Restored m b source arena top phase B d roots frontier eta accuracy initial final := by
  let r1 := run rememberAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct rememberAssignments {initial with pc:=0} rfl
  obtain ⟨hD1,hRoots1,hFront1,hZero1⟩:=remember_values {initial with pc:=0}
  have hMemory1 : r1.memory=initial.memory := run_memory rememberAssignments {initial with pc:=0}
  have hReals1 : r1.registers=initial.registers := run_reals rememberAssignments {initial with pc:=0}
  let r2 := restorePrecisionResult {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=restorePrecision_execute {r1 with pc:=0} rfl
  obtain ⟨hMemory2,hIndex2,hReals2⟩:=restorePrecision_frames {r1 with pc:=0}
  have hMem2 : r2.memory=r1.memory := hMemory2
  obtain ⟨hTop2,hEta2,hAccuracy2⟩:=restore_saved_precision base eta accuracy {r1 with pc:=0}
    ((remember_top {initial with pc:=0}).trans hTop)
    (by simpa only [hMemory1] using hEta)
    (by simpa only [hMemory1] using hAccuracy)
  obtain ⟨tp,r3,hRun3,hHalt3,hClock3,hPc3,hTop3,hMemory3,hSlots3,hIndex3,hReals3⟩:=
    NLANaturalStackFrames.popProgram_correct 16 base
      (savedWords m b source arena top phase B d childSource childArena request)
      {r2 with pc:=0} rfl rfl hTop2
      (by simpa only [hMem2,hMemory1] using hWords)
  have hD3 : r3.indices 33200=d :=
    (hIndex3 33200 (by decide)).trans ((hIndex2 33200 (by decide)).trans (hD1.trans hCount))
  have hRoots3 : r3.indices 33201=roots :=
    (hIndex3 33201 (by decide)).trans ((hIndex2 33201 (by decide)).trans (hRoots1.trans hRoots))
  have hFront3 : r3.indices 33202=frontier :=
    (hIndex3 33202 (by decide)).trans ((hIndex2 33202 (by decide)).trans (hFront1.trans hFront))
  have hZero3 : r3.indices 33310=0 :=
    (hIndex3 33310 (by decide)).trans ((hIndex2 33310 (by decide)).trans hZero1)
  let r4 := run rebuildAssignments {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct rebuildAssignments {r3 with pc:=0} rfl
  obtain ⟨hCache4,hM4,hBits4,hSource4,hB4,hTop4,hPhase4,hCount4,hRoots4,hFront4,hQuery4⟩:=
    rebuild_values m b source arena top phase B d childSource childArena request roots frontier
      {r3 with pc:=0} hSlots3 hD3 hRoots3 hFront3 hZero3
  have hMemory4 : r4.memory=r3.memory := run_memory rebuildAssignments {r3 with pc:=0}
  have hReals4 : r4.registers=r3.registers := run_reals rebuildAssignments {r3 with pc:=0}
  let ticks := 4+1+(7+1+(tp+1+(26+1+0)))
  have hTrace : ChainExecution returnSources initial ticks r4 := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
  let final : MachineState := {r4 with pc:=returnSize}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute returnProgram ticks initial=some final := by
    simpa only [hInitial] using return_trace_executes initial r4 ticks hTrace
  refine ⟨ticks,final,hAll,return_halted final rfl,rfl,?_,?_⟩
  · dsimp [ticks,returnClock]
    omega
  · refine ⟨hCache4,hM4,hBits4,hSource4,hB4,hTop4,hPhase4,hCount4,hRoots4,hFront4,hQuery4,
      ?_,?_,?_,?_,?_⟩
    · exact (congrFun hReals4 6000).trans ((hReals3 6000 (by decide)).trans hEta2)
    · exact (congrFun hReals4 6001).trans ((hReals3 6001 (by decide)).trans hAccuracy2)
    · exact hMemory4.trans (hMemory3.trans (hMemory2.trans hMemory1))
    · intro i hi
      exact (assignments_high_frame rebuildAssignments (Or.inr rfl) {r3 with pc:=0} i hi).trans
        ((hIndex3 i (by omega)).trans ((hIndex2 i (by omega)).trans
        (assignments_high_frame rememberAssignments (Or.inl rfl) {initial with pc:=0} i hi)))
    · intro i hi
      exact (congrFun hReals4 i).trans ((hReals3 i (by omega)).trans
        ((hReals2 i hi).trans (congrFun hReals1 i)))

end NLARootDerivativeReturnExecution
end

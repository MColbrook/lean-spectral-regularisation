module

public import SpectralRegularisation.Implementation.RootFactorReturnProgramWork

@[expose] public section

/-! Attributed SAME-code/proof strengthening of ROOT RootFactorReturnExecutionWork.
The original source/objects are unchanged and repeated proof credit is zero.
New output retains the two internally derived result-cache words33201/33202.
The actual factor return reads the saved natural/centre words, rather
than accepting a decoded parent state, and preserves all coefficient memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorReturnMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler NLARootFactorReturn

theorem returnProgram_correct_with_result_cache
    (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front : ℕ)
    (centreRe centreIm : ℝ) (initial : MachineState) (hpc : initial.pc=0)
    (hTop : initial.indices 5=base+18)
    (hWords : ∀ i<16,initial.memory (base+i)=
      ((returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag).getD i 0:ℝ))
    (hRe : initial.memory (base+16)=centreRe) (hIm : initial.memory (base+17)=centreIm)
    (hD : initial.indices 18=d) (hRoots : initial.indices 19=roots) (hFront : initial.indices 20=front) :
    ∃ ticks final,execute returnProgram ticks initial=some final ∧ Halted returnProgram final ∧
      final.pc=384 ∧ ticks ≤ returnClock (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag) ∧
      Rebuilt m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front final ∧
      final.indices 33201=roots ∧ final.indices 33202=front ∧
      final.registers 6000=centreRe ∧ final.registers 6001=centreIm ∧ final.memory=initial.memory ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run NLARootDerivativeReturnProgram.rememberAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct NLARootDerivativeReturnProgram.rememberAssignments {initial with pc:=0} rfl
  obtain ⟨hD1,hRoots1,hFront1,hZero1⟩:=NLARootDerivativeReturnProgram.remember_values {initial with pc:=0}
  have hMem1 : r1.memory=initial.memory := run_memory _ {initial with pc:=0}
  have hReal1 : r1.registers=initial.registers := run_reals _ {initial with pc:=0}
  let r2:=restorePrecisionResult {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=restorePrecision_execute {r1 with pc:=0} rfl
  obtain ⟨hMem2,hIndex2,hReal2⟩:=restorePrecision_frames {r1 with pc:=0}
  have hR2Mem : r2.memory=r1.memory := hMem2
  obtain ⟨hTop2,hRe2,hIm2⟩:=restore_saved_precision base centreRe centreIm {r1 with pc:=0}
    ((NLARootDerivativeReturnProgram.remember_top {initial with pc:=0}).trans hTop)
    (by simpa only [hMem1] using hRe) (by simpa only [hMem1] using hIm)
  obtain ⟨tp,r3,hRun3,hHalt3,hClock3,hPc3,hTop3,hMem3,hSlots3,hIndex3,hReal3⟩:=
    NLANaturalStackFrames.popProgram_correct 16 base
      (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag)
      {r2 with pc:=0} rfl rfl hTop2
      (by simpa only [hR2Mem,hMem1] using hWords)
  have hD3 : r3.indices 33200=d :=
    (hIndex3 33200 (by decide)).trans ((hIndex2 33200 (by decide)).trans (hD1.trans hD))
  have hRoots3 : r3.indices 33201=roots :=
    (hIndex3 33201 (by decide)).trans ((hIndex2 33201 (by decide)).trans (hRoots1.trans hRoots))
  have hFront3 : r3.indices 33202=front :=
    (hIndex3 33202 (by decide)).trans ((hIndex2 33202 (by decide)).trans (hFront1.trans hFront))
  let r4:=run rebuildAssignments {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct rebuildAssignments {r3 with pc:=0} rfl
  have hBuilt4:=rebuild_values m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front
    {r3 with pc:=0} hSlots3 hTop3 hD3 hRoots3 hFront3
  have hMem4 : r4.memory=r3.memory := run_memory _ {r3 with pc:=0}
  have hReal4 : r4.registers=r3.registers := run_reals _ {r3 with pc:=0}
  let ticks:=4+1+(7+1+(tp+1+(29+1+0)))
  have hTrace : ChainExecution returnSources initial ticks r4 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
  let final : MachineState:={r4 with pc:=384}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute returnProgram ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 384
    simpa [returnProgram,returnSources,hInitial,final] using h
  refine ⟨ticks,final,hAll,return_halted final rfl,rfl,by dsimp [ticks,returnClock];omega,
    hBuilt4.pc_transfer 384,?_,?_,?_,?_,?_,?_,?_⟩
  · have hKeep : r4.indices 33201=r3.indices 33201 := by
      apply run_index_outside
      simp [rebuildAssignments,NLANaturalIndexCode.destination]
    exact hKeep.trans hRoots3
  · have hKeep : r4.indices 33202=r3.indices 33202 := by
      apply run_index_outside
      simp [rebuildAssignments,NLANaturalIndexCode.destination]
    exact hKeep.trans hFront3
  · exact (congrFun hReal4 6000).trans ((hReal3 6000 (by decide)).trans hRe2)
  · exact (congrFun hReal4 6001).trans ((hReal3 6001 (by decide)).trans hIm2)
  · exact hMem4.trans (hMem3.trans (hMem2.trans hMem1))
  · intro i hi
    exact (rebuild_high_frame {r3 with pc:=0} i hi).trans
      ((hIndex3 i (by omega)).trans ((hIndex2 i (by omega)).trans
      (NLARootDerivativeReturnProgram.assignments_high_frame _ (Or.inl rfl) {initial with pc:=0} i hi)))
  · intro i hi
    exact (congrFun hReal4 i).trans ((hReal3 i (by omega)).trans
      ((hReal2 i hi).trans (congrFun hReal1 i)))

end NLARootFactorReturnMetadata
end

module

public import SpectralRegularisation.Implementation.RootRecursiveCoreProgramWork
public import SpectralRegularisation.Implementation.RootFactorSavedWordsWork

@[expose] public section

/-! Actual first-factor result materialization before sibling scratch reuse.
All four kernel executions are derived from ordinary pointers, original root
words and the saved parent frame. No child execution or future clock is an
input to this endpoint. The source child arena is recorded for the next call.
Attribution: checked assignment compiler, copy/rescale, frame stores and
sequential composition are reused unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstChildCopy
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootFactorChildSetup
  NLARootFactorFrameWords NLARootFactorReturn

def copyProgram : Program :=
  chainCode NLARootRecursiveCoreProgram.firstCopySources 0 66++[.halt]

theorem copy_length : copyProgram.length=67 := by
  rw [copyProgram,List.length_append,chainCode_length,
    NLARootRecursiveCoreProgram.firstCopy_source_size]
  rfl

theorem copy_halted (s : MachineState) (hpc : s.pc=66) : Halted copyProgram s := by
  have h:=instruction_at_prefix (chainCode NLARootRecursiveCoreProgram.firstCopySources 0 66) [] .halt
  rw [chainCode_length,NLARootRecursiveCoreProgram.firstCopy_source_size] at h
  simpa only [Halted,copyProgram,hpc] using h

theorem copyProgram_correct
    (m b source work top phase B k inner outer Fo Go tag frame parentArena childArena : ℕ)
    (hk : k ≤ m) (hWork : work=parentArena+2*m)
    (hFrameAfter : parentArena+2*m ≤ frame) (hChildAfter : frame+18 ≤ childArena)
    (values : Fin k→ℂ) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 33300=m) (hW : initial.indices 33303=work)
    (hK : initial.indices 32009=k) (hRoots : initial.indices 33201=childArena)
    (hFrame : initial.indices 33510=frame)
    (hWords : ∀ j : Fin k,readComplex initial.memory childArena j.val=values j)
    (hSaved : ∀ i<16,initial.memory (frame+i)=
      ((returnWords m b source work top phase B k inner outer 0 0 Fo Go tag).getD i 0:ℝ)) :
    ∃ ticks final,execute copyProgram ticks initial=some final ∧ Halted copyProgram final ∧
      final.pc=66 ∧ ticks ≤ 23*k+51 ∧
      final.indices 33201=parentArena ∧ final.indices 33202=childArena ∧
      final.indices 33513=childArena ∧ final.indices 33510=frame ∧
      (∀ j : Fin k,readComplex final.memory parentArena j.val=2*values j) ∧
      (∀ i<16,final.memory (frame+i)=
        ((returnWords m b source work top phase B k inner outer parentArena childArena Fo Go tag).getD i 0:ℝ)) ∧
      (∀ x,(x<parentArena ∨ parentArena+2*k ≤ x) →
        x≠frame+10 → x≠frame+11 → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run firstCopyAssignments initial
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct firstCopyAssignments initial hpc
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hRun1' : execute firstCopyProgram 6 {initial with pc:=0}=some r1 := by
    simpa [firstCopyProgram,firstCopyAssignments,r1,hInitial] using hRun1
  obtain ⟨hN1,hSource1,hTarget1,hRoots1,hFrame1⟩:=
    firstCopy_values m k parentArena childArena initial hM hK (hW.trans hWork) hRoots
  obtain ⟨tc,r2,hRun2,hHalt2,hPc2,hClock2,hN2,hTarget2,hFront2,hWords2,hMemory2,hIndex2,hReal2⟩:=
    NLARootRescaledCopy.rescaleProgram_correct k childArena parentArena
      (Or.inl (by omega)) {r1 with pc:=0} rfl hN1 hSource1 hTarget1
  have hRoots2 : r2.indices 33201=childArena :=
    (hIndex2 33201 (by decide) (by decide)).trans hRoots1
  have hFrame2 : r2.indices 33510=frame :=
    (hIndex2 33510 (by decide) (by decide)).trans (hFrame1.trans hFrame)
  let r3:=run saveFirstAssignments {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct saveFirstAssignments {r2 with pc:=0} rfl
  obtain ⟨hRoots3,hRestart3,hArena3,hFrame3⟩:=
    saveFirst_values parentArena childArena {r2 with pc:=0} hTarget2 hRoots2
  have hFrame3' : r3.indices 33510=frame := hFrame3.trans hFrame2
  let r4:=storedPair 10 33201 33202 {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4⟩:=storePair_execute 10 33201 33202 (by decide) (by decide) {r3 with pc:=0} rfl
  have hMem1 : r1.memory=initial.memory := run_memory _ _
  have hMem3 : r3.memory=r2.memory := run_memory _ _
  have hReal1 : r1.registers=initial.registers := run_reals _ _
  have hReal3 : r3.registers=r2.registers := run_reals _ _
  have hSaved3 : ∀ i<16,r3.memory (frame+i)=
      ((returnWords m b source work top phase B k inner outer 0 0 Fo Go tag).getD i 0:ℝ) := by
    intro i hi
    rw [hMem3]
    exact (hMemory2 (frame+i) (Or.inr (by omega))).trans
      ((congrFun hMem1 _).trans (hSaved i hi))
  have hSaved4:=NLARootFactorSavedWords.store_first_child
    m b source work top phase B k inner outer Fo Go tag frame parentArena childArena
    {r3 with pc:=0} hFrame3' hRoots3 hRestart3 hSaved3
  obtain ⟨hMemory4,hIndex4,hReal4⟩:=storePair_frames 10 33201 33202 {r3 with pc:=0}
  have hPrefix4 : ∀ x,x<frame → r4.memory x=r3.memory x := by
    intro x hx
    apply hMemory4 x
    · rw [hFrame3'];omega
    · rw [hFrame3'];omega
  let ticks:=6+1+(tc+1+(4+1+(8+1+0)))
  have hTrace : ChainExecution NLARootRecursiveCoreProgram.firstCopySources initial ticks r4 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1' hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
  let final : MachineState:={r4 with pc:=66}
  have hAll : execute copyProgram ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] 66
    have hNonempty : NLARootRecursiveCoreProgram.firstCopySources≠[] := by
      simp [NLARootRecursiveCoreProgram.firstCopySources]
    simpa [copyProgram,hInitial,hNonempty] using h
  refine ⟨ticks,final,hAll,copy_halted final rfl,rfl,by dsimp [ticks];omega,
    (hIndex4 33201 (by decide) (by decide)).trans hRoots3,
    (hIndex4 33202 (by decide) (by decide)).trans hRestart3,
    (hIndex4 33513 (by decide) (by decide)).trans hArena3,
    (hIndex4 33510 (by decide) (by decide)).trans hFrame3',?_,hSaved4,?_,?_,?_⟩
  · intro j
    have hRead4 : readComplex r4.memory parentArena j.val=readComplex r3.memory parentArena j.val :=
      NLARootDerivativePreparationExecution.readComplex_prefix r4.memory r3.memory
        parentArena k frame (by omega) hPrefix4 j.val j.isLt
    have hRead1 : readComplex r1.memory childArena j.val=values j := by rw [hMem1];exact hWords j
    change readComplex r4.memory parentArena j.val=_
    rw [hRead4,hMem3]
    exact (hWords2 j.val j.isLt).trans (by rw [hRead1])
  · intro x hx h10 h11
    have hKeep4 : r4.memory x=r3.memory x := by
      apply hMemory4 x <;> rw [hFrame3'] <;> omega
    exact hKeep4.trans ((congrFun hMem3 x).trans ((hMemory2 x hx).trans (congrFun hMem1 x)))
  · intro i hi
    have hKeep3 : r3.indices i=r2.indices i :=
      high_frame saveFirstAssignments (Or.inr (Or.inr (Or.inr rfl))) {r2 with pc:=0} i hi
    have hKeep1 : r1.indices i=initial.indices i :=
      high_frame firstCopyAssignments (Or.inr (Or.inr (Or.inl rfl))) initial i hi
    exact (hIndex4 i (by omega) (by omega)).trans (hKeep3.trans
      ((hIndex2 i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans hKeep1))
  · intro i hi
    exact (hReal4 i (by omega)).trans ((congrFun hReal3 i).trans
      ((hReal2 i (by omega)).trans (congrFun hReal1 i)))

end NLARootFirstChildCopy
end

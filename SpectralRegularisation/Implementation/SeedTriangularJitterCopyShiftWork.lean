module

public import SpectralRegularisation.Implementation.SeedTriangularJitterAllocatedStateWork
public import SpectralRegularisation.Implementation.SeedTriangularJitterGeometryWork
public import SpectralRegularisation.Implementation.ComplexSortShiftCopyWork

@[expose] public section

/-! Actual allocator, ordinary matrix copy, exact second step and real
diagonal loop. Only positive dimension and the source span are required. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterCopyShift
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLASeedTriangularJitterAllocatedProgram NLASeedTriangularJitterAllocatedSave
  NLASeedTriangularJitterAllocatedState NLARootSeedDiagonalShift

structure ShiftedResult (initial current : MachineState) : Prop where
  cache : Cache initial current
  matrix : readMatrix current.memory (initial.indices 31) (initial.indices 0)=
    shiftedTriangular (readMatrix initial.memory (initial.indices 91065) (initial.indices 0))
      (initial.registers 90000/(8*(initial.indices 0:ℝ)))
  step : current.registers 190=initial.registers 90000/(8*(initial.indices 0:ℝ))
  memory : ∀ x,x < initial.indices 31 ∨ initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ x →
    current.memory x=initial.memory x
  indices : ∀ i,90000 ≤ i → i < 100000 ∨ 102000 ≤ i → current.indices i=initial.indices i
  reals : ∀ i,193 ≤ i → current.registers i=initial.registers i

theorem copy_shift_execution (initial : MachineState) (hp : initial.pc=0) (hn : 0 < initial.indices 0)
    (hspan : initial.indices 91065+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks current,execute triangularJitterProgram ticks initial=some current ∧ current.pc=address 5 ∧
      ticks ≤ 12*(initial.indices 0*initial.indices 0)+7*initial.indices 0+63 ∧
      ShiftedResult initial current := by
  let savedRaw:=run saveAssignments {initial with pc:=0}
  let saved:=callResult 0 1 savedRaw
  have hsRaw:=program_correct saveAssignments {initial with pc:=0} rfl
  have heSave : execute triangularJitterProgram 37 initial=some saved := by
    simpa only [save_length] using execute_call 0 1 (program saveAssignments) (by decide) rfl
      initial savedRaw (by simpa [address] using hp) saveAssignments.length hsRaw.1 hsRaw.2.1
  have hsCache : Cache initial saved := by
    have hc:=(cache_saved {initial with pc:=0}).pc_transfer initial.pc (address 1)
    simpa only [saved,savedRaw,callResult,relocateState] using hc
  have hsMemory : saved.memory=initial.memory := run_memory saveAssignments {initial with pc:=0}
  have hsReals : saved.registers=initial.registers := run_reals saveAssignments {initial with pc:=0}
  let copyRaw:=run copyAssignments {saved with pc:=0}
  let copyReady:=callResult 1 2 copyRaw
  have hcRaw:=program_correct copyAssignments {saved with pc:=0} rfl
  have heCopySetup : execute triangularJitterProgram 4 saved=some copyReady :=
    execute_call 1 2 (program copyAssignments) (by decide) rfl saved copyRaw rfl 3 hcRaw.1 hcRaw.2.1
  have hcABI:=copy_abi hsCache
  have hcN : copyReady.indices 0=2*(initial.indices 0*initial.indices 0) := hcABI.1
  have hcSource : copyReady.indices 15=initial.indices 91065 := hcABI.2.1
  have hcOutput : copyReady.indices 16=initial.indices 31 := hcABI.2.2
  have hcCache : Cache initial copyReady :=
    hsCache.transfer (fun i hi=>copy_index_frame _ i (by have :=hi.1;omega)
      (by have :=hi.1;omega) (by have :=hi.1;omega))
  have hcMemory : copyReady.memory=initial.memory :=
    (run_memory copyAssignments {saved with pc:=0}).trans hsMemory
  have hcReals : copyReady.registers=initial.registers :=
    (run_reals copyAssignments {saved with pc:=0}).trans hsReals
  obtain ⟨copyTicks,copiedRaw,heCopyRaw,hhCopy,hCopyWords,hCopyMemoryRaw,hCopyCount,hCopyIndices,hCopyClock⟩:=
    copyWordsProgram_correct (2*(initial.indices 0*initial.indices 0)) (initial.indices 91065)
      (initial.indices 31) {copyReady with pc:=0} rfl hcN hcSource hcOutput (Or.inr hspan)
  let copied:=callResult 2 3 copiedRaw
  have heCopy : execute triangularJitterProgram (copyTicks+1) copyReady=some copied :=
    execute_call 2 3 copyWordsProgram (by decide) rfl copyReady copiedRaw rfl _ heCopyRaw hhCopy
  have hcopiedCache : Cache initial copied :=
    hcCache.transfer (fun i hi=>hCopyIndices i (by have :=hi.1;omega))
  have hcopiedReals (i : ℕ) (hi : 9 ≤ i) : copied.registers i=initial.registers i :=
    (NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 copyTicks
      {copyReady with pc:=0} copiedRaw NLAComplexSortShiftCopy.copy_real_writes heCopyRaw i hi).trans (congrFun hcReals i)
  have hcopiedMemory (x : ℕ) (hx : x < initial.indices 31 ∨
      initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ x) : copied.memory x=initial.memory x :=
    (hCopyMemoryRaw x hx).trans (congrFun hcMemory x)
  have hcopiedMatrix : readMatrix copied.memory (initial.indices 31) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91065) (initial.indices 0) := by
    ext i j
    have hlt:=rowMajor_lt (initial.indices 0) i.val j.val i.is_lt j.is_lt
    change Complex.mk (copiedRaw.memory (initial.indices 31+2*(initial.indices 0*i.val+j.val)))
      (copiedRaw.memory (initial.indices 31+2*(initial.indices 0*i.val+j.val)+1))=
      Complex.mk (initial.memory (initial.indices 91065+2*(initial.indices 0*i.val+j.val)))
        (initial.memory (initial.indices 91065+2*(initial.indices 0*i.val+j.val)+1))
    apply Complex.ext
    · change copiedRaw.memory (initial.indices 31+2*(initial.indices 0*i.val+j.val))=
        initial.memory (initial.indices 91065+2*(initial.indices 0*i.val+j.val))
      exact (hCopyWords (2*(initial.indices 0*i.val+j.val)) (by omega)).trans (congrFun hcMemory _)
    · change copiedRaw.memory (initial.indices 31+2*(initial.indices 0*i.val+j.val)+1)=
        initial.memory (initial.indices 91065+2*(initial.indices 0*i.val+j.val)+1)
      have hw:=hCopyWords (2*(initial.indices 0*i.val+j.val)+1) (by omega)
      have hh : copiedRaw.memory (initial.indices 31+2*(initial.indices 0*i.val+j.val)+1)=
          copyReady.memory (initial.indices 91065+2*(initial.indices 0*i.val+j.val)+1) := by
        simpa only [Nat.add_assoc] using hw
      exact hh.trans (congrFun hcMemory _)
  obtain ⟨heStepRaw,hhStep,hpcStep,hStepValue,hStepMemory,hStepIndices,hStepReals⟩:=
    NLASeedTriangularJitterProgram.stepProgram_correct {copied with pc:=0} rfl
      (by rw [hcopiedCache.n];exact hn)
  let stepRaw:=NLASeedTriangularJitterProgram.stepResult {copied with pc:=0}
  let stepReady:=callResult 3 4 stepRaw
  have heStep : execute triangularJitterProgram 5 copied=some stepReady :=
    execute_call 3 4 NLASeedTriangularJitterProgram.stepProgram (by decide) rfl copied stepRaw rfl 4 heStepRaw hhStep
  have hstepCache : Cache initial stepReady :=
    hcopiedCache.transfer (fun i hi=>congrFun hStepIndices i)
  have hBeta : stepReady.registers 190=initial.registers 90000/(8*(initial.indices 0:ℝ)) := by
    rw [hcopiedCache.n,hcopiedReals 90000 (by omega)] at hStepValue
    exact hStepValue
  have hstepMemory : stepReady.memory=copied.memory := hStepMemory
  obtain ⟨shiftRaw,heShiftRaw,hhShift,hpcShift,hShiftRaw⟩:=
    NLASeedTriangularJitter.diagonalShiftProgram_correct {stepReady with pc:=0} rfl
  let current:=callResult 4 5 shiftRaw
  have heShift : execute triangularJitterProgram (7*initial.indices 0+9+1) stepReady=some current := by
    have he:=execute_call 4 5 NLASeedTriangularJitterProgram.diagonalShiftProgram (by decide) rfl
      stepReady shiftRaw rfl _ heShiftRaw hhShift
    simpa only [hstepCache.n] using he
  have hShift : NLASeedTriangularJitter.Result stepReady current :=
    ⟨hShiftRaw.memory,hShiftRaw.step,hShiftRaw.indices,hShiftRaw.reals⟩
  have he01:=NLAScalarTrialSelector.execute_trans triangularJitterProgram 37 4 initial saved copyReady heSave heCopySetup
  have he02:=NLAScalarTrialSelector.execute_trans triangularJitterProgram _ (copyTicks+1) initial copyReady copied he01 heCopy
  have he03:=NLAScalarTrialSelector.execute_trans triangularJitterProgram _ 5 initial copied stepReady he02 heStep
  have he04:=NLAScalarTrialSelector.execute_trans triangularJitterProgram _ _ initial stepReady current he03 heShift
  refine ⟨37+4+(copyTicks+1)+5+(7*initial.indices 0+9+1),current,he04,rfl,?_,⟨?_,?_,hShift.step.trans hBeta,?_,?_,?_⟩⟩
  · nlinarith only [hCopyClock]
  · exact hstepCache.transfer (fun i hi=>hShift.indices i hi.2)
  · have hm:=hShift.matrix
    rw [hstepCache.n,hstepCache.base,hBeta,hstepMemory,hcopiedMatrix] at hm
    exact hm
  · intro x hx
    have hm:=hShift.memory_frame x (by rw [hstepCache.n,hstepCache.base];exact hx)
    exact hm.trans ((congrFun hstepMemory x).trans (hcopiedMemory x hx))
  · intro i hi hj
    have hr : current.indices i=stepReady.indices i := by
      apply hShift.indices
      rcases hj with hj|hj
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hs : saved.indices i=initial.indices i := save_index_frame {initial with pc:=0} i hj
    have hc : copyReady.indices i=saved.indices i :=
      copy_index_frame _ i (by omega) (by omega) (by omega)
    exact hr.trans ((congrFun hStepIndices i).trans ((hCopyIndices i (by omega)).trans (hc.trans hs)))
  · intro i hi
    exact (hShift.reals i hi).trans ((hStepReals i (by omega)).trans (hcopiedReals i (by omega)))

end NLASeedTriangularJitterCopyShift
end

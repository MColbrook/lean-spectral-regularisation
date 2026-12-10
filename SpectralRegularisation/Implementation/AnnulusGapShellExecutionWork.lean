module

/- Whole actual gap search followed by a conditional circle/shell return.
   Both branches and every read/index/control step belong to one fixed code. -/
public import SpectralRegularisation.Implementation.AnnulusGapShellMachineWork
public import SpectralRegularisation.Implementation.AnnulusGapCircleExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapShellExecution
open DeterministicSpectralRegularisation NLAAnnulusGapScanData
  NLAAnnulusGapCircleExecution NLAAnnulusGapShellMachine

theorem gapShellProgram_correct (g h left right : ℕ) (factor : ℝ) (hg : g ≤ h+1)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs g h left right factor initial) :
    ∃ ticks final,execute gapShellProgram ticks initial=some final ∧ Halted gapShellProgram final ∧
      final.pc=26 ∧ ticks ≤ 9*(h+1-g)+17 ∧ final.memory=initial.memory ∧
      final.indices 15=left ∧ final.indices 16=right ∧
      (∀ i,i ≤ 2 ∨ 20 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,4 ≤ i → final.registers i=initial.registers i) ∧
      ((final.indices 3=0 ∧ final.indices 4=h+1 ∧
        final.registers 0=initial.memory (left+(g-1)) ∧
        final.registers 1=initial.memory (right+h) ∧
        ∀ t,g ≤ t → t ≤ h → initial.memory (left+t) < initial.memory (right+(t-1))*factor) ∨
       ∃ k,g ≤ k ∧ k ≤ h ∧ final.indices 3=1 ∧ final.indices 4=k ∧
        initial.memory (right+(k-1))*factor ≤ initial.memory (left+k) ∧
        final.registers 2=(initial.memory (right+(k-1))+initial.memory (left+k))/2 ∧
        ∀ t,g ≤ t → t<k → initial.memory (left+t) < initial.memory (right+(t-1))*factor) := by
  obtain ⟨tc,middle,circle,hCircle,hCircleHalt,hPc,hClock,hDone,hMemory,hIndices,hValue,hKeep,hReals,hNats⟩ :=
    circleProgram_correct g h left right factor hg initial hpc hInput
  have hPrefix := execute_circle_prefix initial circle tc hCircle
  have hG : circle.indices 1=g := (congrFun hIndices 1).trans hDone.lower
  have hH : circle.indices 2=h := (congrFun hIndices 2).trans hDone.upper
  have hLeft : circle.indices 15=left := (congrFun hIndices 15).trans hDone.leftBase
  have hRight : circle.indices 16=right := (congrFun hIndices 16).trans hDone.rightBase
  rcases hDone.result with hNone|hFound
  · have hFlag : circle.indices 3=0 := (congrFun hIndices 3).trans hNone.1
    let final := shellReturn g h left right circle
    have hTail : execute gapShellProgram 7 circle=some final :=
      shell_return_execute g h left right circle hPc hFlag hG hH hLeft hRight
    have hFull : execute gapShellProgram (tc+7) initial=some final := by
      rw [execute_add,hPrefix,Option.bind_some]
      exact hTail
    obtain ⟨hFM,hFR,hFI,hF3,hF4⟩ := shell_return_frames g h left right circle
    obtain ⟨hV0,hV1⟩ := shell_return_values g h left right circle
    refine ⟨tc+7,final,hFull,program_halted final rfl,rfl,by omega,hFM.trans hMemory,?_,?_,?_,?_,Or.inl ?_⟩
    · simpa [final,shellReturn] using hLeft
    · simpa [final,shellReturn] using hRight
    · intro i hi
      exact (hFI i hi).trans (hNats i hi)
    · intro i hi
      exact (hFR i (by omega)).trans (hReals i hi)
    · refine ⟨hF3.trans hFlag,hF4.trans ((congrFun hIndices 4).trans hNone.2),
        hV0.trans (congrFun hMemory (left+(g-1))),hV1.trans (congrFun hMemory (right+h)),?_⟩
      intro t hgt hth
      exact hDone.previous t hgt (by rw [hNone.2];omega)
  · have hFlag : circle.indices 3=1 := (congrFun hIndices 3).trans hFound.1
    let final := circleReturn circle
    have hTail : execute gapShellProgram 2 circle=some final := circle_return_execute circle hPc hFlag
    have hFull : execute gapShellProgram (tc+2) initial=some final := by
      rw [execute_add,hPrefix,Option.bind_some]
      exact hTail
    obtain ⟨hFM,hFR,hFI,hF3,hF4⟩ := circle_return_frames circle
    let k := middle.indices 4
    have hMidpoint : final.registers 2=(initial.memory (right+(k-1))+initial.memory (left+k))/2 := by
      change circle.registers 2=_
      rw [hValue,hFound.2.2.2.1,hFound.2.2.2.2]
    refine ⟨tc+2,final,hFull,program_halted final rfl,rfl,by omega,hFM.trans hMemory,?_,?_,?_,?_,Or.inr ?_⟩
    · simpa [final,circleReturn] using hLeft
    · simpa [final,circleReturn] using hRight
    · intro i hi
      exact (hFI i hi).trans (hNats i hi)
    · intro i hi
      exact (congrFun hFR i).trans (hReals i hi)
    · exact ⟨k,hDone.cursorLower,hFound.2.1,hF3.trans hFlag,
        hF4.trans (congrFun hIndices 4),hFound.2.2.1,hMidpoint,hDone.previous⟩

end NLAAnnulusGapShellExecution
end

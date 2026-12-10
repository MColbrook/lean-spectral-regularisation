module

/- Actual degree-to-targets execution on both source degree ranges. Reuses
   the charged large-degree quotient program with attribution; no target,
   quotient, prepared cache or successful trace is a final hypothesis. -/
public import SpectralRegularisation.Implementation.AnnulusTargetCountsWork
public import SpectralRegularisation.Implementation.AnnulusTargetCountMachineWork
public import SpectralRegularisation.Implementation.RootSplitParameterExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusTargetCountExecution
open DeterministicSpectralRegularisation NLAAnnulusTargetCounts NLAAnnulusTargetCountMachine

theorem targetProgram_correct (m : ℕ) (hm : 2 ≤ m) (initial : MachineState)
    (hpc : initial.pc=0) (hM : initial.indices 0=m) :
    ∃ ticks final, execute targetProgram ticks initial=some final ∧ Halted targetProgram final ∧
      ticks ≤ 6*m+32 ∧ final.indices 0=m+1 ∧ final.indices 4400=m ∧
      final.indices 4401=targetLower m ∧ final.indices 4402=targetUpper m ∧
      final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i∈[15,17,197], final.indices i=initial.indices i) ∧
      (∀ i, 4420 ≤ i → final.indices i=initial.indices i) := by
  let selected := selectedState initial
  have hSelect : execute targetProgram 2 initial=some selected := selector_execute initial hpc
  obtain ⟨hSelectMemory,hSelectReals,hSelectIndices⟩ := selected_frames initial
  have hSelectedCount : selected.indices 0=m := (hSelectIndices 0 (by decide)).trans hM
  let start : MachineState := {selected with pc:=0}
  have hStartCount : start.indices 0=m := hSelectedCount
  by_cases hSmall : m ≤ 200
  · have hSelectedPc : selected.pc=2 := by
      simp [selected,selectedState,hM,show m < 201 by omega]
    have hStart : relocateState selector.length start=selected := by
      change {selected with pc:=2+0}=selected
      rw [Nat.add_zero,←hSelectedPc]
    have hRun := embedProgram_execute selector smallProgram largeCode .halt 5 start
      (smallState start) (small_execute start rfl)
    rw [←small_embed,hStart] at hRun
    have hHalt := embedProgram_halt_target selector smallProgram largeCode .halt
      (smallState start) (small_halted start)
    rw [←small_embed] at hHalt
    let final := relocateState selector.length (smallState start)
    obtain ⟨hN,hDegree,hG,hH⟩ := small_values start
    obtain ⟨hMemory,hReals,hIndices⟩ := small_frames start
    refine ⟨7,final,?_,hHalt,by omega,?_,?_,?_,?_,hMemory.trans hSelectMemory,
      hReals.trans hSelectReals,?_,?_⟩
    · rw [show 7=2+5 by decide,execute_add,hSelect,Option.bind_some]
      exact hRun
    · exact hN.trans (congrArg (·+1) hStartCount)
    · exact hDegree.trans hStartCount
    · exact hG.trans (small_targets m hSmall).1.symm
    · exact hH.trans ((congrArg (·-1) hStartCount).trans (small_targets m hSmall).2.symm)
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      exact (hIndices i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hSelectIndices i (by omega))
    · intro i hi
      exact (hIndices i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hSelectIndices i (by omega))
  · have hLarge : 200 < m := by omega
    have hSelectedPc : selected.pc=8 := by
      simp [selected,selectedState,hM,show ¬ m < 201 by omega]
    have hBefore : (selector++smallCode).length=8 := by simp [selector,smallCode,smallProgram_length]
    have hStart : relocateState (selector++smallCode).length start=selected := by
      rw [hBefore]
      change {selected with pc:=8+0}=selected
      rw [Nat.add_zero,←hSelectedPc]
    obtain ⟨ticks,result,hParam,hParamHalt,hParamPc,hExact,hClock,hN,hOrder0,hDegree,hG,hH,
        hOrder,hDerivDegree,hDilation,hMemory,hReals,hPointers,hHigh⟩ :=
      NLARootSplitParameterExecution.parameterProgram_correct m hLarge start rfl hStartCount
    have hRun := embedProgram_execute (selector++smallCode)
      NLARootSplitParameterProgram.parameterProgram [] .halt ticks start result hParam
    rw [←large_embed,hStart] at hRun
    have hHalt := embedProgram_halt_target (selector++smallCode)
      NLARootSplitParameterProgram.parameterProgram [] .halt result hParamHalt
    rw [←large_embed] at hHalt
    let final := relocateState (selector++smallCode).length result
    refine ⟨2+ticks,final,?_,hHalt,by omega,hN,hDegree,
      hG.trans (large_targets m hLarge).1.symm,hH.trans (large_targets m hLarge).2.symm,
      hMemory.trans hSelectMemory,hReals.trans hSelectReals,?_,?_⟩
    · rw [execute_add,hSelect,Option.bind_some]
      exact hRun
    · intro i hi
      have hNot : i≠198 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        omega
      exact (hPointers i hi).trans (hSelectIndices i hNot)
    · intro i hi
      exact (hHigh i hi).trans (hSelectIndices i (by omega))

end NLAAnnulusTargetCountExecution
end

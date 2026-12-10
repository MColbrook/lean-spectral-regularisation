module

public import SpectralRegularisation.Implementation.BrentKungGatherCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungOutputCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungGatherCalls NLAMatrixMemoryRefinement

/-- Complete ordinary copy-out and return metadata. The output may overlap
old inputs, which the preceding accumulation phase has finished reading. -/
theorem output_trace (backend : UniformBackend) (k e arena output : ℕ) (s : MachineState)
    (hpc : s.pc=address backend 14) (hK : s.indices 9000=k) (hE : s.indices 9001=e)
    (hCount : s.indices 9011=k*k) (hArena : s.indices 9005=arena) (hOutput : s.indices 9004=output)
    (hSeparate : output+2*(k*k) ≤ arena) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ Halted (rootProgram backend) final ∧
      final.pc=address backend 17 ∧ ticks ≤ 11*(k*k)+20 ∧
      readMatrix final.memory output k=readMatrix s.memory arena k ∧
      final.indices 0=k ∧ final.indices 1=e ∧ final.indices 16=output ∧
      (∀ x, (x < output ∨ output+2*(k*k) ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend 14 15 copyAssignments s
  have hSetup := setup_execute backend 14 15 copyAssignments (by decide) rfl s hpc
  change execute (rootProgram backend) 6 s=some t at hSetup
  obtain ⟨hCount',hArena',hOutput',hStride⟩ := copy_values backend (k*k) arena output s hCount hArena hOutput
  obtain ⟨ticks,result,hRun,hHalt,hPc,hValues,hMemory,hFinalCount,hIndices,hRegisters,hClock⟩ :=
    NLAToomStridedGather.gatherProgram_correct (k*k) arena output 1 {t with pc := 0}
      rfl hCount' hArena' hOutput' hStride (by decide) (Or.inl hSeparate)
  let u := callResult backend 15 16 result
  have hCall : execute (rootProgram backend) (ticks+1) t=some u :=
    execute_call backend 15 16 NLAToomStridedGather.gatherProgram (by decide) rfl
      t result (prepared_pc backend 14 15 copyAssignments s) ticks hRun hHalt
  have hUHigh : ∀ i, 9000 ≤ i → u.indices i=s.indices i := by
    intro i hi
    exact (hIndices i (by omega)).trans
      (prepared_high backend 14 15 copyAssignments s (by simp [copyAssignments,destination]) i hi)
  let final := prepared backend 16 17 returnAssignments u
  have hReturn : execute (rootProgram backend) 5 u=some final :=
    setup_execute backend 16 17 returnAssignments (by decide) rfl u rfl
  obtain ⟨hKf,hEf,hOutputF⟩ := return_values backend k e output u
    ((hUHigh 9000 (by decide)).trans hK) ((hUHigh 9001 (by decide)).trans hE)
    ((hUHigh 9004 (by decide)).trans hOutput)
  refine ⟨6+((ticks+1)+5),final,?_,root_halted backend final rfl,rfl,by omega,?_,
    hKf,hEf,hOutputF,?_,?_,?_⟩
  · rw [execute_add,hSetup,Option.bind_some,execute_add,hCall,Option.bind_some]
    exact hReturn
  · ext i j
    have hIndex := rowMajor_lt k i.val j.val i.isLt j.isLt
    have h := hValues (k*i.val+j.val) hIndex
    change readMatrix result.memory output k i j=readMatrix s.memory arena k i j
    simpa only [one_mul,show t.memory=s.memory from prepared_memory backend 14 15 copyAssignments s,
      readMatrix,NLAMatrixBlockGather.complexWord,NLAToomStridedGather.complexWord] using h
  · intro x hx
    change u.memory x=s.memory x
    exact (hMemory x hx).trans (congrFun (prepared_memory backend 14 15 copyAssignments s) x)
  · intro i hi
    exact (prepared_high backend 16 17 returnAssignments u (by simp [returnAssignments,destination]) i hi).trans (hUHigh i hi)
  · intro i hi
    exact (congrFun (prepared_registers backend 16 17 returnAssignments u) i).trans
      ((hRegisters i (by omega)).trans (congrFun (prepared_registers backend 14 15 copyAssignments s) i))

end NLABrentKungOutputCalls

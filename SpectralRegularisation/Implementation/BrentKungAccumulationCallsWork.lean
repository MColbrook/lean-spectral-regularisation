module

public import SpectralRegularisation.Implementation.BrentKungGatherCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungAccumulationCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungGatherCalls NLABrentKungBlockMemory NLAMatrixMemoryRefinement

def unitState (s : MachineState) : MachineState :=
  {s with pc := 2, registers := Function.update (Function.update s.registers 8 1) 9 0}

theorem unit_execute (s : MachineState) (hpc : s.pc=0) :
    execute unitProgram 2 s=some (unitState s) := by
  simp [execute,step,unitProgram,unitState,hpc]

theorem unit_halted (s : MachineState) : Halted unitProgram (unitState s) := by
  simp [Halted,unitState,unitProgram]

/-- The unit scalar is actually loaded after the square call, before AXPY. -/
theorem accumulation_trace (backend : UniformBackend) (k source accumulator : ℕ) (s : MachineState)
    (hpc : s.pc=address backend 10) (hCount : s.indices 9011=k*k)
    (hSource : s.indices 9015=source) (hAccumulator : s.indices 9005=accumulator)
    (hSeparate : accumulator+2*(k*k) ≤ source) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend 13 ∧
      ticks ≤ 22*(k*k)+14 ∧
      readMatrix final.memory accumulator k=readMatrix s.memory accumulator k+readMatrix s.memory source k ∧
      (∀ x, (x < accumulator ∨ accumulator+2*(k*k) ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend 10 11 accumulateAssignments s
  have hSetup := setup_execute backend 10 11 accumulateAssignments (by decide) rfl s hpc
  change execute (rootProgram backend) 5 s=some t at hSetup
  obtain ⟨hCount',hSource',hAccumulator'⟩ := accumulate_values backend (k*k) source accumulator s hCount hSource hAccumulator
  let u := callResult backend 11 12 (unitState {t with pc := 0})
  have hUnit : execute (rootProgram backend) 3 t=some u :=
    execute_call backend 11 12 unitProgram (by decide) rfl t (unitState {t with pc := 0})
      (prepared_pc backend 10 11 accumulateAssignments s) 2 (unit_execute _ rfl) (unit_halted _)
  have hScalar : NLAToomWeightedAccumulate.inputValue ({u with pc := 0}:MachineState)=(1:ℂ) := by
    apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue,u,callResult,relocateState,unitState]
  obtain ⟨ticks,result,hRun,hHalt,hPc,hValues,hMemory,hFinalCount,hIndices,hRegisters,hClock⟩ :=
    NLAToomWeightedAccumulate.accumulateProgram_correct (k*k) source accumulator 1 {u with pc := 0}
      rfl hCount' hSource' hAccumulator' hScalar (Or.inl hSeparate)
  let final := callResult backend 12 13 result
  have hCall : execute (rootProgram backend) (ticks+1) u=some final :=
    execute_call backend 12 13 NLAToomWeightedAccumulate.accumulateProgram (by decide) rfl
      u result rfl ticks hRun hHalt
  have hUMemory : u.memory=s.memory := prepared_memory backend 10 11 accumulateAssignments s
  refine ⟨5+(3+(ticks+1)),final,?_,rfl,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,hSetup,Option.bind_some,execute_add,hUnit,Option.bind_some]
    exact hCall
  · apply accumulated_matrix
    intro i hi
    change NLAToomWeightedAccumulate.complexWord result.memory accumulator i=_
    simpa only [one_mul,hUMemory] using hValues i hi
  · intro x hx
    change result.memory x=s.memory x
    exact (hMemory x hx).trans (congrFun hUMemory x)
  · intro i hi
    change result.indices i=s.indices i
    exact (hIndices i (by omega)).trans
      (prepared_high backend 10 11 accumulateAssignments s (by simp [accumulateAssignments,destination]) i hi)
  · intro i hi
    change result.registers i=s.registers i
    have hUnitRegister : u.registers i=t.registers i := by
      simp [u,callResult,relocateState,unitState,Function.update_of_ne (by omega : i≠8),
        Function.update_of_ne (by omega : i≠9)]
    exact (hRegisters i (by omega)).trans (hUnitRegister.trans
      (congrFun (prepared_registers backend 10 11 accumulateAssignments s) i))

end NLABrentKungAccumulationCalls

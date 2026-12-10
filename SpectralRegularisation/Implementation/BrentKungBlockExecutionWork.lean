module

public import SpectralRegularisation.Implementation.BrentKungLoopWork

@[expose] public section

noncomputable section
namespace NLABrentKungBlockExecution
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
open NLABrentKungBlockProgram NLABrentKungBlockSetup NLABrentKungBlockMemory
open NLABrentKungLoopData NLABrentKungInitialization NLABrentKungLoop NLABrentKungBlockCount
open NLABrentKungBlockProduct NLABrentKungOutputCalls NLAMatrixMemoryRefinement

def blockClock (backend : UniformBackend) (k e : ℕ) : ℝ :=
  (blockCount e k:ℝ)*roundBudget backend k+19*((k*k:ℕ):ℝ)+50

/-- Whole ordinary rectangular multiplication. The only backend is the
checked fixed square program; no tile, product or execution witness is input. -/
theorem rootProgram_correct (backend : UniformBackend) (k e a b output arena : ℕ) (hk : 0 < k)
    (hA : a+2*k*e ≤ arena) (hB : b+2*e*k ≤ arena) (hOutput : output+2*(k*k) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0)
    (hK : initial.indices 0=k) (hE : initial.indices 1=e)
    (hLeft : initial.indices 15=a) (hRight : initial.indices 16=b)
    (hDestination : initial.indices 17=output) (hArena : initial.indices 18=arena) :
    ∃ ticks final, execute (rootProgram backend) ticks initial=some final ∧ Halted (rootProgram backend) final ∧
      final.pc=address backend 17 ∧ (ticks:ℝ) ≤ blockClock backend k e ∧
      readMatrix final.memory output k=readRect initial.memory a k e*readRect initial.memory b e k ∧
      final.indices 0=k ∧ final.indices 1=e ∧ final.indices 16=output ∧
      final.indices 9020=workspaceEnd backend k arena ∧
      (∀ x, (x < output ∨ output+2*(k*k) ≤ x) →
        (x < arena ∨ workspaceEnd backend k arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ i, 9050 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨ti,s,hInit,hPc,hInitClock,hInvariant⟩ :=
    initialization_trace backend k e a b output arena initial hpc hK hE hLeft hRight hDestination hArena
  obtain ⟨tl,t,hLoop,hLoopPc,hLoopClock,hComplete⟩ :=
    loop_trace initial backend k e a b output arena hk hA hB (blockCount e k) 0 (by omega) s hPc hInvariant
  have hProduct : readMatrix t.memory arena k=readRect initial.memory a k e*readRect initial.memory b e k := by
    rw [hComplete.accumulated]
    exact cumulative_complete _ _ (blockCount e k) (count_covers e k hk)
  obtain ⟨tout,final,hOutputRun,hHalt,hFinalPc,hOutputClock,hValues,hCountK,hCountE,hReturned,hMemory,hIndices,hRegisters⟩ :=
    output_trace backend k e arena output t hLoopPc hComplete.layout.side hComplete.layout.inner
      hComplete.layout.square hComplete.layout.arena_eq hComplete.layout.output_eq hOutput
  refine ⟨ti+(tl+tout),final,?_,hHalt,hFinalPc,?_,hValues.trans hProduct,hCountK,hCountE,hReturned,?_,?_,?_,?_⟩
  · rw [execute_add,hInit,Option.bind_some,execute_add,hLoop,Option.bind_some]
    exact hOutputRun
  · have hIC : (ti:ℝ) ≤ 8*((k*k:ℕ):ℝ)+29 := by exact_mod_cast hInitClock
    have hOC : (tout:ℝ) ≤ 11*((k*k:ℕ):ℝ)+20 := by exact_mod_cast hOutputClock
    unfold blockClock
    simp only [Nat.cast_add]
    linarith only [hIC,hOC,hLoopClock]
  · exact (hIndices 9020 (by decide)).trans hComplete.layout.workspace
  · intro x hOut hWork
    exact (hMemory x hOut).trans (hComplete.memory x hWork)
  · intro i hi
    exact (hIndices i (by omega)).trans (hComplete.indices i hi)
  · intro i hi
    exact (hRegisters i hi).trans (hComplete.registers i hi)

end NLABrentKungBlockExecution

module

public import SpectralRegularisation.Implementation.BrentKungGatherCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungProductCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungGatherCalls NLAMatrixMemoryRefinement

/-- Actual square-product setup and backend execution, with its own derived
fixed constant. Neither a product value nor an execution trace is supplied. -/
theorem square_product_trace (backend : UniformBackend) (k left right output : ℕ) (s : MachineState)
    (hpc : s.pc=address backend 8) (hK : s.indices 9000=k)
    (hLeft : s.indices 9013=left) (hRight : s.indices 9014=right) (hOutput : s.indices 9015=output) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend 10 ∧
      (ticks:ℝ) ≤ backend.constant*((max 1 k:ℕ):ℝ)^backend.exponent+7 ∧
      readMatrix final.memory output k=readMatrix s.memory left k*readMatrix s.memory right k ∧
      (∀ x, (x < output ∨ output+2*k*k ≤ x) →
        (x < NLAMatrixRootSetup.rawEnd k left right output ∨
          NLAUniformMatrixRoot.workspaceEnd backend.radix backend.rank k left right output ≤ x) →
        final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend 8 9 productAssignments s
  have hSetup := setup_execute backend 8 9 productAssignments (by decide) rfl s hpc
  change execute (rootProgram backend) 6 s=some t at hSetup
  obtain ⟨hK',hLeft',hRight',hOutput'⟩ := product_values backend k left right output s hK hLeft hRight hOutput
  obtain ⟨ticks,result,hRun,hHalt,hPc,hValues,hClock,hMemory,hIndices,hRegisters⟩ :=
    backend.standalone k left right output {t with pc := 0} rfl hK' hLeft' hRight' hOutput'
  let final := callResult backend 9 10 result
  have hCall : execute (rootProgram backend) (ticks+1) t=some final :=
    execute_call backend 9 10 backend.program (by decide) rfl t result
      (prepared_pc backend 8 9 productAssignments s) ticks hRun hHalt
  refine ⟨6+(ticks+1),final,?_,rfl,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  · simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hClock]
  · change readMatrix result.memory output k=readMatrix s.memory left k*readMatrix s.memory right k
    simpa only [show t.memory=s.memory from prepared_memory backend 8 9 productAssignments s] using hValues
  · intro x hRaw hWork
    change result.memory x=s.memory x
    exact (hMemory x hRaw hWork).trans (congrFun (prepared_memory backend 8 9 productAssignments s) x)
  · intro i hi
    change result.indices i=s.indices i
    exact (hIndices i (by omega)).trans
      (prepared_high backend 8 9 productAssignments s (by simp [productAssignments,destination]) i hi)
  · intro i hi
    change result.registers i=s.registers i
    exact (hRegisters i (by omega)).trans (congrFun (prepared_registers backend 8 9 productAssignments s) i)

end NLABrentKungProductCalls

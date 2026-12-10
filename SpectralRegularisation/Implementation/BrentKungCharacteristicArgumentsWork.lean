module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup

theorem integration_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Inputs e source mbase B s)
    (hTrace : s.indices 16=traceBase e B) (hEnd : s.indices 17=integratedBase backend radix e B) :
    let ready := prepared backend radix 2 3 integrationAssignments s
    Cache backend radix e source mbase B ready ∧ ready.indices 0=e ∧
      ready.indices 15=traceBase e B+2 ∧ ready.indices 16=integratedBase backend radix e B := by
  have hInput : Inputs e source mbase B (prepared backend radix 2 3 integrationAssignments s) := by
    constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,integrationAssignments,
      run,applyAssignment,value,destination,h.degree,h.sourceBase,h.modulusBase,h.workspace]
  refine ⟨⟨hInput,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,integrationAssignments,
      run,applyAssignment,value,destination,h.degree,hTrace,hEnd,reciprocalBase,expArena]

theorem scale_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Cache backend radix e source mbase B s) :
    let ready := prepared backend radix 4 5 scaleAssignments s
    ready.indices 15=integratedBase backend radix e B ∧ ready.indices 16=e+1 := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,scaleAssignments,
    run,applyAssignment,value,destination,h.integratedPointer,h.count]

theorem exp_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Cache backend radix e source mbase B s) :
    let ready := prepared backend radix 7 8 expAssignments s
    ready.indices 0=e+1 ∧ ready.indices 1=e+1 ∧ ready.indices 15=integratedBase backend radix e B ∧
      ready.indices 16=reciprocalBase backend radix e B ∧ ready.indices 17=expArena backend radix e B := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,expAssignments,
    run,applyAssignment,value,destination,h.count,h.integratedPointer,h.reciprocalPointer,h.expPointer]

theorem reverse_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Cache backend radix e source mbase B s) (hEnd : s.indices 5018=workspaceEnd backend radix e B) :
    let ready := prepared backend radix 9 10 reverseAssignments s
    ready.indices 0=e+1 ∧ ready.indices 15=reciprocalBase backend radix e B ∧
      ready.indices 16=integratedBase backend radix e B ∧ ready.indices 12025=workspaceEnd backend radix e B := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,reverseAssignments,
    run,applyAssignment,value,destination,h.count,h.integratedPointer,h.reciprocalPointer,hEnd]

theorem return_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Cache backend radix e source mbase B s) (hEnd : s.indices 12025=workspaceEnd backend radix e B) :
    let ready := prepared backend radix 11 12 returnAssignments s
    ready.indices 0=e+1 ∧ ready.indices 16=integratedBase backend radix e B ∧
      ready.indices 17=workspaceEnd backend radix e B := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,returnAssignments,
    run,applyAssignment,value,destination,h.count,h.integratedPointer,hEnd]

end NLABrentKungCharacteristicArguments

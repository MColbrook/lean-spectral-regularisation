module

public import SpectralRegularisation.Implementation.BrentKungTraceGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram NLABrentKungTraceSetup

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Inputs e source mbase B s)
    (hK : s.indices 1=NLABrentKungPowerFamiliesProgram.side e)
    (hTranspose : s.indices 16=NLABrentKungPowerFamiliesProgram.transposeBase e B)
    (hLaurent : s.indices 17=NLABrentKungPowerFamiliesProgram.laurentBase e B)
    (hOutput : s.indices 18=NLABrentKungPowerFamiliesProgram.workBase e B)
    (hArena : s.indices 19=NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B) :
    let ready := prepared backend radix 2 3 matrixAssignments s
    Cache radix e source mbase B ready ∧
      ready.indices 0=NLABrentKungPowerFamiliesProgram.side e ∧ ready.indices 1=e ∧
      ready.indices 15=NLABrentKungPowerFamiliesProgram.laurentBase e B ∧
      ready.indices 16=NLABrentKungPowerFamiliesProgram.transposeBase e B ∧
      ready.indices 17=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      ready.indices 18=NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      matrixAssignments,run,applyAssignment,value,destination,h.degree,h.sourceBase,h.modulusBase,h.workspace,
      hK,hTranspose,hLaurent,hOutput,hArena]
  all_goals simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    matrixAssignments,run,applyAssignment,value,destination,h.degree,hK,hTranspose,hLaurent,hOutput,hArena]

set_option maxRecDepth 8192 in
theorem return_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Cache radix e source mbase B s)
    (hEnd : s.indices 9020=NLABrentKungTraceGeometry.workspaceEnd backend radix e B) :
    let ready := prepared backend radix 4 5 returnAssignments s
    ready.indices 0=e ∧ ready.indices 1=NLABrentKungPowerFamiliesProgram.side e ∧
      ready.indices 16=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      ready.indices 17=NLABrentKungTraceGeometry.workspaceEnd backend radix e B := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
    returnAssignments,run,applyAssignment,value,destination,h.degree,h.side,h.outputBase,hEnd]

end NLABrentKungTraceArguments

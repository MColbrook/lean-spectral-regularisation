module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSelectedNearTermWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def initializeNearWord:Program:=[.indexLiteral 193221 0 1,.indexLiteral 193187 1 2,.indexAdd 193186 193185 193187 3,
  .literal 193199 0 4,.write 193185 193199 5,.write 193186 193199 6,.halt]
def clearedNearState(a:MachineState):MachineState:=
  {a with
    pc:=6
    indices:=Function.update (Function.update (Function.update a.indices 193221 0) 193187 1) 193186 (a.indices 193185+1)
    registers:=Function.update a.registers 193199 0
    memory:=Function.update (Function.update a.memory (a.indices 193185) 0) (a.indices 193185+1) 0}
theorem initialize_near_word(a:MachineState)(pc:a.pc=0):
    let f:=clearedNearState a
    execute initializeNearWord 6 a=some f ∧ Halted initializeNearWord f ∧ f.indices 193221=0 ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 193185) 0=0 ∧
      (∀y,y≠a.indices 193185 → y≠a.indices 193185+1 → f.memory y=a.memory y) ∧
      (∀j,j≠193221 → j≠193187 → j≠193186 → f.indices j=a.indices j) ∧
      ∀j,j≠193199 → f.registers j=a.registers j:=by
  intro f
  refine ⟨?_,rfl,?_,?_,?_,?_,?_⟩
  · simp [f,clearedNearState,initializeNearWord,execute,step,pc]
  · simp [f,clearedNearState]
  · apply Complex.ext <;>simp [f,clearedNearState,NLAPolynomialDegree.readComplex]
  · intro y low high;simp [f,clearedNearState,Function.update_apply,low,high]
  · intro j z o p;simp [f,clearedNearState,Function.update_apply,z,o,p]
  · intro j out;simp [f,clearedNearState,Function.update_apply,out]
end NLARootBatch.LocalTarget
end

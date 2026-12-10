module

public import SpectralRegularisation.Implementation.RootBatchMomentScaledCopyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def setSingletonProductScale : Program := [.literal 192520 8 1,.halt]
def afterSingletonProductScale (a : MachineState) : MachineState :=
  {a with pc:=1,registers:=Function.update a.registers 192520 8}
def setSingletonDiagonalScale : Program := [.literal 192521 32 1,.mul 192520 192521 187464 2,.halt]
def afterSingletonDiagonalScale (a : MachineState) : MachineState :=
  {a with
    pc:=2,
    registers:=(Function.update (Function.update a.registers 192521 32)
      192520 (32*a.registers 187464))}
theorem set_singleton_product_scale (a : MachineState) (pc : a.pc=0) :
    execute setSingletonProductScale 1 a=some (afterSingletonProductScale a) ∧
      Halted setSingletonProductScale (afterSingletonProductScale a) ∧
      (afterSingletonProductScale a).registers 192520=8 ∧
      (afterSingletonProductScale a).indices=a.indices ∧ (afterSingletonProductScale a).memory=a.memory := by
  refine ⟨?_,rfl,?_,rfl,rfl⟩ <;>simp [execute,step,setSingletonProductScale,afterSingletonProductScale,pc]
theorem set_singleton_diagonal_scale (a : MachineState) (pc : a.pc=0) :
    execute setSingletonDiagonalScale 2 a=some (afterSingletonDiagonalScale a) ∧
      Halted setSingletonDiagonalScale (afterSingletonDiagonalScale a) ∧
      (afterSingletonDiagonalScale a).registers 192520=32*a.registers 187464 ∧
      (afterSingletonDiagonalScale a).indices=a.indices ∧ (afterSingletonDiagonalScale a).memory=a.memory := by
  refine ⟨?_,rfl,?_,rfl,rfl⟩ <;>simp [execute,step,setSingletonDiagonalScale,afterSingletonDiagonalScale,pc]
#print axioms set_singleton_product_scale
#print axioms set_singleton_diagonal_scale
end NLARootBatch.MomentConstruction
end

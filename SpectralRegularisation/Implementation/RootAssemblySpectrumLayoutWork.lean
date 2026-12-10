module


public import SpectralRegularisation.Implementation.RootAssemblyGridStoppedShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyParentSpectrumInputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyPrivateReturn

def base (n d child:ℕ):=child+words d+4*(n*n)

def parentArgs:List Assignment:=[
  .literal 57 0,.literal 58 2,.literal 59 4,.literal 60 6,.add 0 150082 57,
  .mul 61 114013 114013,.mul 61 60 61,.mul 62 58 114013,.add 61 61 62,
  .add 61 150100 61,.mul 62 150082 150082,.mul 62 59 62,.add 63 61 62,.add 31 63 57]
def childArgs:List Assignment:=[
  .literal 42 0,.literal 44 1,.literal 58 2,.add 43 114013 42,
  .mul 45 43 43,.mul 45 58 45,.add 40 150100 45,
  .sub 46 150082 43,.mul 46 58 46,.add 41 63 46]
def saveZ:Program:=[.copy 90 8 1,.copy 91 13 2,.halt]
def restoreZ:Program:=[.copy 8 90 1,.copy 13 91 2,.halt]

theorem parent_args (s:MachineState):
    let g:=run parentArgs {s with pc:=0}
    let out:=base (s.indices 150082) (s.indices 114013) (s.indices 150100)
    g.indices 0=s.indices 150082 ∧ g.indices 31=out ∧ g.indices 63=out ∧
    (∀ i,111≤ i → g.indices i=s.indices i):=by
  intro g out
  refine ⟨?_,?_,?_,?_⟩
  all_goals try solve | simp [g,out,base,words,parentArgs,run,applyAssignment,destination,value,Nat.mul_assoc]
  intro j hj
  apply run_index_outside;simp [parentArgs,destination];omega

theorem child_args (s:MachineState):
    let g:=run childArgs {s with pc:=0}
    let d:=s.indices 114013
    g.indices 40=s.indices 150100+2*(d*d) ∧ g.indices 41=s.indices 63+2*(s.indices 150082-d) ∧
    g.indices 42=0 ∧ g.indices 43=d ∧ g.indices 44=1 ∧ (∀ j,111≤j → g.indices j=s.indices j):=by
  intro g d
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [g,d,childArgs,run,applyAssignment,destination,value,Nat.mul_assoc]
  intro j hj
  apply run_index_outside;simp [childArgs,destination];omega

def saved (s:MachineState):MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 90 (s.registers 8)) 91 (s.registers 13)}
def restored (s:MachineState):MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 8 (s.registers 90)) 13 (s.registers 91)}
theorem save_shift (s:MachineState):execute saveZ 2 {s with pc:=0}=some (saved s) ∧ Halted saveZ (saved s):=by
  constructor
  · simp [execute,step,saveZ,saved]
  · rfl
theorem restore_shift (s:MachineState):execute restoreZ 2 {s with pc:=0}=some (restored s) ∧ Halted restoreZ (restored s):=by
  constructor
  · simp [execute,step,restoreZ,restored]
  · rfl

end NLARootAssemblySpectrumWrite
end

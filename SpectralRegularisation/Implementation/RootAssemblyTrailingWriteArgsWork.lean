module


public import SpectralRegularisation.Implementation.RootAssemblyChildCropWork
public import SpectralRegularisation.Implementation.RealWeightedBlockAxpyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def startWord (n d base:ℕ):=base+2*((n-d)*n+(n-d))

def args : List Assignment := [
  .literal 119 0,.literal 120 1,.literal 121 2,
  .add 20 150082 119,.add 0 114013 119,.sub 122 20 0,
  .mul 123 122 20,.add 123 123 122,.mul 123 121 123,
  .add 17 91065 123,.add 16 150100 119,.add 111 17 119,
  .add 114 0 119,.add 115 20 120,.mul 115 121 115]

theorem args_ready (s:MachineState) :
    let n:=s.indices 150082
    let d:=s.indices 114013
    let dest:=startWord n d (s.indices 91065)
    let g:=run args {s with pc:=0}
    g.indices 0=d ∧ g.indices 20=n ∧ g.indices 16=s.indices 150100 ∧ g.indices 17=dest ∧
    g.indices 111=dest ∧ g.indices 114=d ∧ g.indices 115=2*(n+1) := by
  simp [args,run,applyAssignment,destination,value,startWord]

def save : Program := [.copy 140 8 1,.literal 8 2 2,.halt]
def restore : Program := [.copy 8 140 1,.halt]

def saved (s:MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 140 (s.registers 8)) 8 2}
def unsaved (s:MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 8 (s.registers 140)}

theorem save_ok (s:MachineState) : execute save 2 {s with pc:=0}=some (saved s) ∧ Halted save (saved s):=by
  constructor
  · simp [execute,step,save,saved]
  · rfl

theorem restore_ok (s:MachineState) : execute restore 1 {s with pc:=0}=some (unsaved s) ∧ Halted restore (unsaved s):=by
  constructor
  · simp [execute,step,restore,unsaved]
  · rfl

end NLARootAssemblyShiftWrite
end

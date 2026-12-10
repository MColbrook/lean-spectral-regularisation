module

public import SpectralRegularisation.Implementation.RootBatchRecordedProxyThinProductWork
public import SpectralRegularisation.Implementation.RootBatchOriginalTargetLabelCellWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
/-- 187702 points just after the starter. Index 187705 selects the record
and 187706 selects a coordinate of each of its two real sign vectors. -/
def cellArgs : List Assignment := [
  .mul 187721 187705 187709,.add 187721 187702 187721,.add 187722 187721 187707,
  .add 187723 187721 187710,.add 187723 187723 187706,.add 187724 187723 187700,
  .mul 187725 187706 187701,.add 187725 187725 187705,.add 187725 187725 187725,.add 187725 187703 187725,
  .add 187726 187725 187707,.mul 187727 187705 187700,.add 187727 187727 187706,.add 187727 187727 187727,
  .add 187727 187704 187727,.add 187728 187727 187707]
def recordPtr (a:MachineState):=a.indices 187702+a.indices 187705*a.indices 187709
def uPtr (a:MachineState):=recordPtr a+a.indices 187710+a.indices 187706
def vPtr (a:MachineState):=uPtr a+a.indices 187700
def leftPtr (a:MachineState):=a.indices 187703+2*(a.indices 187706*a.indices 187701+a.indices 187705)
def rightPtr (a:MachineState):=a.indices 187704+2*(a.indices 187705*a.indices 187700+a.indices 187706)
theorem cell_addresses (a:MachineState)(one:a.indices 187707=1):
    let f:=run cellArgs a
    f.indices 187721=recordPtr a ∧ f.indices 187722=recordPtr a+1 ∧
    f.indices 187723=uPtr a ∧ f.indices 187724=vPtr a ∧
    f.indices 187725=leftPtr a ∧ f.indices 187726=leftPtr a+1 ∧
    f.indices 187727=rightPtr a ∧ f.indices 187728=rightPtr a+1 := by
  simp [cellArgs,run,applyAssignment,destination,value,recordPtr,uPtr,vPtr,leftPtr,rightPtr,one,two_mul]

def storeCell : Program := [.read 187721 187721 1,.read 187722 187722 2,
  .read 187723 187723 3,.read 187724 187724 4,.mul 187725 187721 187723 5,.mul 187726 187722 187723 6,
  .literal 187727 0 7,.write 187725 187725 8,.write 187726 187726 9,.write 187727 187724 10,.write 187728 187727 11,.halt]
def storeMem (a:MachineState) :=
  let v:=fun i=>a.memory (a.indices i)
  Function.update (Function.update (Function.update (Function.update a.memory (a.indices 187725) (v 187721*v 187723))
    (a.indices 187726) (v 187722*v 187723)) (a.indices 187727) (v 187724)) (a.indices 187728) 0
def stored (a:MachineState):MachineState:=
  let v:=fun i=>a.memory (a.indices i)
  let r:=Function.update (Function.update (Function.update (Function.update a.registers 187721 (v 187721))
    187722 (v 187722)) 187723 (v 187723)) 187724 (v 187724)
  {a with pc:=11,registers:=Function.update (Function.update (Function.update r 187725 (v 187721*v 187723))
    187726 (v 187722*v 187723)) 187727 0,memory:=storeMem a}
theorem store_cell (a:MachineState)(pc:a.pc=0):execute storeCell 11 a=some (stored a) ∧ Halted storeCell (stored a):=by
  refine ⟨?_,rfl⟩
  simp [storeCell,stored,storeMem,execute,step,pc]
end NLARootBatch.Log.Nominal
end

module

public import SpectralRegularisation.Implementation.RootBatchGatherLayoutWork
public import SpectralRegularisation.Implementation.RootBatchSaveSelectedDirectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Gather
def panelAllocation : List Assignment:=[
  .literal 176996 0,.literal 176997 1,.literal 176998 2,.literal 176999 10000,
  .add 177002 31 176996,.add 177003 0 176996,.add 177004 107700 176996,
  .add 176994 0 176997,.add 176995 107700 176997,.mul 177005 176999 176994,
  .mul 177005 177005 176995,.mul 176994 0 107700,.mul 176994 176998 176994,
  .add 177006 177005 176994,.add 177001 177002 177005,.add 177000 177002 177006,.add 31 177000 176994]
def panelImage (a : MachineState) :=run panelAllocation a
theorem allocate_direction_panels (a : MachineState) (pc : a.pc=0) :
    execute (program panelAllocation) 17 a=some (panelImage a) ∧ Halted (program panelAllocation) (panelImage a) ∧
    (panelImage a).memory=a.memory ∧ (panelImage a).indices 177002=a.indices 31 ∧
    (panelImage a).indices 177003=a.indices 0 ∧ (panelImage a).indices 177004=a.indices 107700 ∧
    (panelImage a).indices 177005=leftBase (a.indices 0) (a.indices 107700) ∧
    (panelImage a).indices 177006=rightBase (a.indices 0) (a.indices 107700) ∧
    (panelImage a).indices 177001=a.indices 31+leftBase (a.indices 0) (a.indices 107700) ∧
    (panelImage a).indices 177000=a.indices 31+rightBase (a.indices 0) (a.indices 107700) ∧
    (panelImage a).indices 31=(panelImage a).indices 177000+2*a.indices 0*a.indices 107700 :=by
  obtain ⟨go,halt,_⟩:=program_correct panelAllocation a pc
  refine ⟨go,halt,run_memory _ _,?_⟩
  simp [panelImage,panelAllocation,run,applyAssignment,destination,value,leftBase,rightBase,Nat.mul_assoc]

theorem selected_slot_below_front {n m B : ℕ} (a : MachineState)
    (dim : a.indices 133012=n) (j : a.indices 143010<m)
    (lp : a.indices 177001=B+leftBase n m) (rp : a.indices 177000=B+rightBase n m)
    (room : B+rightBase n m+2*n*m≤a.indices 31) (left : Bool) :
    directionSlot a left+2*n≤a.indices 31:=by
  have lim:=Nat.mul_le_mul_left (2*n) j
  rw [Nat.mul_succ] at lim
  have re : 2*(a.indices 143010*n)=2*n*a.indices 143010:=by ring
  cases left <;> simp only [directionSlot,directionPanel,Bool.false_eq_true,ite_false,if_true,dim,lp,rp,re] <;> unfold rightBase at * <;> omega
end NLARootBatch.Packed
end

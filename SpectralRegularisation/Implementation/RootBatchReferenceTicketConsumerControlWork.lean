module

public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedTicketFrameWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def tickTicketRow:List Assignment:=[.literal 192463 1,.literal 192464 2,.add 192460 192460 192464,.add 192461 192461 192463]
def startTicketRows:List Assignment:=[.literal 192461 0,.add 192462 192403 192461]
def startFineTicketSweep:List Assignment:=[.literal 192463 1,.literal 192464 0,.add 190345 192400 192464,
  .add 192465 190302 192463,.add 192460 191520 192464,
  .mul 192466 192400 192407,.add 192466 192466 192401,.mul 192466 192466 191522,
  .add 192460 192460 192466,.add 192460 192460 192466]
theorem tick_ticket_row (a:MachineState):
   let f:=run tickTicketRow a
   f.indices 192460=a.indices 192460+2 ∧ f.indices 192461=a.indices 192461+1 ∧
    ∀ k,k∉[192460,192461,192463,192464] → f.indices k=a.indices k:=by
  intro f;refine ⟨?_,?_,?_⟩ <;> first | (intro k ok;simp at ok;simp [f,tickTicketRow,run,applyAssignment,value,destination,Function.update_apply,ok]) |
    simp [f,tickTicketRow,run,applyAssignment,value,destination]
theorem start_ticket_rows (a:MachineState):
  let f:=run startTicketRows a
  f.indices 192461=0 ∧ f.indices 192462=a.indices 192403 ∧ ∀ k,k∉[192461,192462] → f.indices k=a.indices k:=by
  intro f;refine ⟨?_,?_,?_⟩ <;> first | (intro k ok;simp at ok;simp [f,startTicketRows,run,applyAssignment,value,destination,Function.update_apply,ok]) |
    simp [f,startTicketRows,run,applyAssignment,value,destination]
theorem start_fine_ticket_sweep(a:MachineState):
  let f:=run startFineTicketSweep a
  f.indices 190345=a.indices 192400 ∧ f.indices 192465=a.indices 190302+1 ∧
  f.indices 192460=a.indices 191520+2*((a.indices 192400*a.indices 192407+a.indices 192401)*a.indices 191522) ∧
  ∀ k,k∉[192460,192463,192464,192465,192466,190345] → f.indices k=a.indices k:=by
  intro f;refine ⟨?_,?_,?_,?_⟩ <;> first | (intro k ok;simp at ok;simp [f,startFineTicketSweep,run,applyAssignment,value,destination,Function.update_apply,ok]) |
    simp [f,startFineTicketSweep,run,applyAssignment,value,destination,two_mul,Nat.add_assoc]
end NLARootBatch.MomentGeometry
end

module

public import SpectralRegularisation.Implementation.RootBatchMomentTicketFieldsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishedFeatureListWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
structure MomentTicketBitState (a : MachineState) (bit : ℕ) (f : MachineState) : Prop where
  flag : f.indices 190510=bit
  zero : f.indices 190528=0
  memory : f.memory=a.memory
  indices : ∀ k,5≤k → k∉[185240,185241,185242,192304,190510,190528] → f.indices k=a.indices k
  registers : ∀ k,4≤k → f.registers k=a.registers k
def guardedMomentTicket (body : Program) := sequenceProgram readMomentTicketBit (spatialBranch body)
def activeMomentPair (side : Bool) := sequenceProgram readMomentTicketRank
  (sequenceProgram (fetchFeatureLabels side) writeMomentBlock)
def processMomentPairTicket (side : Bool) := guardedMomentTicket (activeMomentPair side)
/-- The inactive branch executes the charged bit read and a literal branch.
It never fetches a vacant cell or reads a vacant moment/product slot. -/
theorem guarded_moment_ticket_off (body : Program) (a : MachineState) (pc : a.pc=0)
    (word : a.memory (a.indices 192460)=0) :
    ∃ t f,execute (guardedMomentTicket body) t a=some f ∧ Halted (guardedMomentTicket body) f ∧
      t≤35 ∧ MomentTicketBitState a 0 f := by
  obtain ⟨u,b,read,hb,cost,flag,zero,mem,ix,re⟩:=read_moment_ticket_bit a pc 0 (Or.inl rfl) (by simpa using word)
  let c:={b with pc:=0}
  obtain ⟨skip,hs⟩:=spatial_branch_false body c rfl flag
  let f:=relocateState readMomentTicketBit.length {c with pc:=1+body.length}
  refine ⟨u+1+1,f,execute_sequence _ _ _ _ _ _ _ read hb skip,halted_sequence _ _ _ hs,
    by omega,?_⟩
  exact ⟨flag,zero,mem,ix,re⟩
/-- This reusable composition theorem accepts an already proved execution
contract for the active body. The final caller discharges that contract with
the actual fine-list fetch and checked q² moment-block program. -/
theorem guarded_moment_ticket_on (body : Program) (a : MachineState) (pc : a.pc=0)
    (word : a.memory (a.indices 192460)=1) (C : ℕ) (Q : MachineState→Prop)
    (pcStable : ∀ f p,Q f → Q {f with pc:=p})
    (runBody : ∀ b,MomentTicketBitState a 1 b →
      ∃ t f,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤C ∧ Q f) :
    ∃ t f,execute (guardedMomentTicket body) t a=some f ∧ Halted (guardedMomentTicket body) f ∧
      t≤C+36 ∧ Q f := by
  obtain ⟨u,b,read,hb,cost,flag,zero,mem,ix,re⟩:=read_moment_ticket_bit a pc 1 (Or.inr rfl) (by simpa using word)
  obtain ⟨v,g,bodyRun,hg,bodyCost,post⟩:=runBody b ⟨flag,zero,mem,ix,re⟩
  let c:={b with pc:=0}
  obtain ⟨go,hh⟩:=spatial_branch_true body c g v rfl flag zero bodyRun hg
  let f:=relocateState readMomentTicketBit.length {g with pc:=1+body.length}
  refine ⟨u+1+(1+v+1),f,execute_sequence _ _ _ _ _ _ _ read hb go,
    halted_sequence _ _ _ hh,by omega,?_⟩
  exact pcStable g _ post
#print axioms guarded_moment_ticket_off
#print axioms guarded_moment_ticket_on
end NLARootBatch.MomentConstruction
end

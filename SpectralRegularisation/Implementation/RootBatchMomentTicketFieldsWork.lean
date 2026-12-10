module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadNaturalFieldWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialOccupiedBranchWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentFullPairBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
/-- Reuse the checked binary field decoder and spatial branch primitive.
Neither a real-to-natural conversion nor an uncharged Boolean read is added. -/
def ticketBitZero : List Assignment := [.literal 190528 0]
def readMomentTicketBit := sequenceProgram (readNaturalField 192460 0 190510) (program ticketBitZero)
def ticketRankPublish : List Assignment := [.literal 192473 0,.add 190521 190436 192473]
def readMomentTicketRank := sequenceProgram (readNaturalField 192460 1 190436) (program ticketRankPublish)
theorem read_moment_ticket_bit (a : MachineState) (pc : a.pc=0) (bit : ℕ) (binary : bit=0 ∨ bit=1)
    (word : a.memory (a.indices 192460)=(bit:ℝ)) :
    ∃ t f,execute readMomentTicketBit t a=some f ∧ Halted readMomentTicketBit f ∧
      t≤33 ∧ f.indices 190510=bit ∧ f.indices 190528=0 ∧ f.memory=a.memory ∧
      (∀ k,5≤k → k∉[185240,185241,185242,192304,190510,190528] → f.indices k=a.indices k) ∧
      (∀ k,4≤k → f.registers k=a.registers k) := by
  obtain ⟨t,b,ex,hb,cost,val,mem,ix,re⟩:=read_natural_field 192460 0 190510 bit (by decide) a pc (by simpa using word)
  let c:={b with pc:=0}
  obtain ⟨post,hf,_⟩:=program_correct ticketBitZero c rfl
  let f:=relocateState (readNaturalField 192460 0 190510).length (run ticketBitZero c)
  have fi (k : ℕ) (outside : k≠190528) : f.indices k=b.indices k := by
    simp [f,c,relocateState,ticketBitZero,run,applyAssignment,destination,value,Function.update_apply,outside]
  have small : bit+1≤2 := by rcases binary with rfl|rfl <;>decide
  have logBound:=Nat.clog_mono_right 2 small
  have two : Nat.clog 2 2=1 := by decide +kernel
  rw [two] at logBound
  refine ⟨t+1+1,f,execute_sequence _ _ _ _ _ _ _ ex hb post,halted_sequence _ _ _ hf,
    by omega,(fi _ (by decide)).trans val,?_,(run_memory _ _).trans mem,?_,?_⟩
  · simp [f,c,relocateState,ticketBitZero,run,applyAssignment,destination,value]
  · intro k lo outside
    have ok:=outside;simp at ok
    exact (fi k (by tauto)).trans (ix k lo (by simp;tauto))
  · intro k lo
    exact (congrFun (run_reals ticketBitZero c) k).trans (re k lo)
theorem read_moment_ticket_rank (a : MachineState) (pc : a.pc=0) (rank : ℕ)
    (word : a.memory (a.indices 192460+1)=(rank:ℝ)) :
    ∃ t f,execute readMomentTicketRank t a=some f ∧ Halted readMomentTicketRank f ∧
      t≤23+11*Nat.clog 2 (rank+1) ∧ f.indices 190436=rank ∧ f.indices 190521=rank ∧ f.memory=a.memory ∧
      (∀ k,5≤k → k∉[185240,185241,185242,192304,190436,190521,192473] → f.indices k=a.indices k) ∧
      (∀ k,4≤k → f.registers k=a.registers k) := by
  obtain ⟨t,b,ex,hb,cost,val,mem,ix,re⟩:=read_natural_field 192460 1 190436 rank (by decide) a pc word
  let c:={b with pc:=0}
  obtain ⟨post,hf,_⟩:=program_correct ticketRankPublish c rfl
  let f:=relocateState (readNaturalField 192460 1 190436).length (run ticketRankPublish c)
  have fi (k : ℕ) (h0 : k≠190521) (h1 : k≠192473) : f.indices k=b.indices k := by
    simp [f,c,relocateState,ticketRankPublish,run,applyAssignment,destination,value,Function.update_apply,h0,h1]
  refine ⟨t+1+2,f,execute_sequence _ _ _ _ _ _ _ ex hb post,halted_sequence _ _ _ hf,
    by omega,(fi _ (by decide) (by decide)).trans val,?_,(run_memory _ _).trans mem,?_,?_⟩
  · simpa [f,c,relocateState,ticketRankPublish,run,applyAssignment,destination,value] using val
  · intro k lo outside
    have ok:=outside;simp at ok
    exact (fi k (by tauto) (by tauto)).trans (ix k lo (by simp;tauto))
  · intro k lo
    exact (congrFun (run_reals ticketRankPublish c) k).trans (re k lo)
#print axioms read_moment_ticket_bit
#print axioms read_moment_ticket_rank
end NLARootBatch.MomentConstruction
end

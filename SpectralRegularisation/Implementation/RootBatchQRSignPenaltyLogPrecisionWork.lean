module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyRadixWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANaturalCeilLog
def penaltyLogArgs : List Assignment:=[.literal 184002 1,.literal 184003 2,.add 184004 91010 184002,.mul 105 130800 184003,.mul 105 105 184004]
def emitPenaltyBits : List Assignment:=[.literal 184003 10,.literal 184004 40,.mul 184001 100 184003,.add 184001 184001 184004,
  .literal 184003 4,.mul 105 130800 184003]
def dimensionLogArgs : List Assignment:=[.literal 184003 2,.mul 131161 184001 184003,.add 131161 131161 100,.literal 184003 1,.add 131161 131161 184003]
def proxyLogFirst := sequenceProgram (program penaltyLogArgs) (sequenceProgram ceilLogProgram (program emitPenaltyBits))
def proxyLogSecond := sequenceProgram ceilLogProgram (program dimensionLogArgs)

theorem read_penalty_precision (a : MachineState) (pc : a.pc=0) (n L:ℕ) (nd:a.indices 130800=n) (lv:a.indices 91010=L):
    ∃ t f,execute proxyLogFirst t a=some f ∧ Halted proxyLogFirst f ∧ t≤3*Nat.clog 2 (2*n*(1+L))+18 ∧
      f.indices 184001=penaltyBits n L ∧ f.indices 105=4*n ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,106≤k → (k<184001 ∨ 184004<k) → f.indices k=a.indices k:=by
  obtain ⟨go,hg,_⟩:=program_correct penaltyLogArgs a pc
  let s:={run penaltyLogArgs a with pc:=0}
  have inp:s.indices 105=2*n*(1+L):=by simp [s,penaltyLogArgs,run,applyAssignment,value,destination,nd,lv];ring
  obtain ⟨g,ex,hh,_,log,_,_,_,_,_,_,mem,reg,ix⟩:=ceilLogProgram_correct (2*n*(1+L)) s rfl inp
  let c:={g with pc:=0}
  have nd2:c.indices 130800=n:=(ix 130800 (by decide) (by decide) (by decide) (by decide)).trans (by simp [s,penaltyLogArgs,run,applyAssignment,destination,nd])
  have lg:c.indices 100=Nat.clog 2 (2*n*(1+L)):=log
  obtain ⟨last,doneH,_⟩:=program_correct emitPenaltyBits c rfl
  have term:=execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ ex hh last)
  have hterm:=halted_sequence (program penaltyLogArgs) _ _ (halted_sequence ceilLogProgram _ _ doneH)
  refine ⟨_,_,term,hterm,by change 5+1+(3*Nat.clog 2 (2*n*(1+L))+5+1+6)≤_;omega,?_,?_,(run_memory _ _).trans (mem.trans (run_memory _ _)),(run_reals _ _).trans (reg.trans (run_reals _ _)),?_⟩
  · change (run emitPenaltyBits c).indices 184001=_;simp [emitPenaltyBits,run,applyAssignment,destination,value,lg,penaltyBits];ring
  · change (run emitPenaltyBits c).indices 105=_;simp [emitPenaltyBits,run,applyAssignment,destination,value,nd2,Nat.mul_comm]
  · intro k hk safe
    have si:s.indices k=a.indices k:=by
      change (run penaltyLogArgs a).indices k=a.indices k
      apply run_index_outside;intro e he eq
      have cuts : ∀ v∈penaltyLogArgs,destination v=105 ∨ (184002≤destination v ∧ destination v≤184004):=by decide +kernel
      have:=cuts e he;omega
    have gi : c.indices k=s.indices k:=ix k (by omega) (by omega) (by omega) (by omega)
    apply (run_index_outside emitPenaltyBits c k ?_).trans (gi.trans si)
    intro e he eq;have cuts : ∀ v∈emitPenaltyBits,destination v=105 ∨ (184001≤destination v ∧ destination v≤184004):=by decide +kernel
    have:=cuts e he;omega
end NLARootBatch.Proxy
end

module

public import SpectralRegularisation.Implementation.RootBatchReferenceTargetOffsetRecordsWork
public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentConstruction

def candidateReadArgs:List Assignment:=[.literal 191402 4,.literal 191403 1,.mul 191404 191401 191402,
  .add 191404 191400 191404,.add 185240 191404 191403,.add 191405 185240 191403,.add 191406 191405 191403]
def loadCandidateCoordinates:Program:=[.read 191407 191404 1,.read 190440 191405 2,.read 190441 191406 3,.halt]
def candidateCoordState (a:MachineState):MachineState:=
  let fn:=Function.update (Function.update (Function.update a.registers 191407 (a.memory (a.indices 191404))) 190440
    (a.memory (a.indices 191405))) 190441 (a.memory (a.indices 191406))
  {a with pc:=3,registers:=fn}
def readCandidate:=sequenceProgram (program candidateReadArgs) (sequenceProgram loadCandidateCoordinates momentReadNatural)

theorem read_candidate_record (I:GridKey) (l bit n:ℕ) (a:MachineState) (pc:a.pc=0) (bound:l≤n)
    (record:TargetRecord I l bit (a.indices 191400+4*a.indices 191401) a.memory):
    ∃ t f,execute readCandidate t a=some f ∧ Halted readCandidate f ∧ t≤26+11*Nat.clog 2 (n+1) ∧
      f.indices 185241=l ∧ f.registers 191407=(bit:ℝ) ∧ f.registers 190440=(I.1:ℝ) ∧ f.registers 190441=(I.2:ℝ) ∧
      f.memory=a.memory ∧ (∀ j,5≤j → j∉[185240,185241,185242,191402,191403,191404,191405,191406] → f.indices j=a.indices j) ∧
      ∀ j,4≤j → j∉[191407,190440,190441] → f.registers j=a.registers j:=by
  obtain ⟨pre,hpre,_⟩:=program_correct candidateReadArgs a pc
  let b:={run candidateReadArgs a with pc:=0}
  let x:=a.indices 191400+4*a.indices 191401
  have ad:b.indices 191404=x ∧ b.indices 185240=x+1 ∧ b.indices 191405=x+2 ∧ b.indices 191406=x+3:=by
    simp [b,x,candidateReadArgs,run,applyAssignment,destination,value,Nat.mul_comm,Nat.add_assoc]
  have bm:b.memory=a.memory:=run_memory _ _
  let c:=candidateCoordState b
  have load:execute loadCandidateCoordinates 3 b=some c:=by simp [loadCandidateCoordinates,execute,step,c,candidateCoordState,show b.pc=0 from rfl]
  have done:Halted loadCandidateCoordinates c:=rfl
  let e:={c with pc:=0}
  have tag:e.registers 191407=(bit:ℝ):=by simp [e,c,candidateCoordState,ad.1,bm,x,record.accepted]
  have xx:e.registers 190440=(I.1:ℝ):=by simp [e,c,candidateCoordState,ad.2.2.1,bm,x,record.xword]
  have yy:e.registers 190441=(I.2:ℝ):=by simp [e,c,candidateCoordState,ad.2.2.2,bm,x,record.yword]
  have rank:e.memory (e.indices 185240)=(l:ℝ):=by change b.memory (b.indices 185240)=_;rw [ad.2.1,bm];exact record.first
  obtain ⟨v,f,rd,hf,vc,lo,fm,fi,fr⟩:=moment_read_natural e rfl l rank
  have clog:=Nat.clog_mono_right 2 (Nat.add_le_add_right bound 1)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hpre (execute_sequence _ _ _ _ _ _ _ load done rd),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,lo,(fr _ (by decide)).trans tag,(fr _ (by decide)).trans xx,
    (fr _ (by decide)).trans yy,fm.trans bm,?_,?_⟩
  · change 7+1+(3+1+v)≤_;omega
  · intro j low guard;simp at guard
    refine (fi j low (by tauto) (by tauto)).trans ?_
    change b.indices j=a.indices j;simp [b,candidateReadArgs,run,applyAssignment,destination,value,Function.update_apply,guard]
  · intro j low guard;simp at guard
    refine (fr j low).trans ?_
    simpa [e,c,candidateCoordState,Function.update_apply,guard] using congrFun (run_reals candidateReadArgs a) j
end NLARootBatch.MomentGeometry
end

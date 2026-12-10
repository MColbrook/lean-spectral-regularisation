module

public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork
public import SpectralRegularisation.Implementation.RootBatchPendingExecutionWork

@[expose] public section

/-! Initialise the contiguous factor bank from the starter's actual core
and flat coordinate vector. Its nominal fields are unused. The subsequent
pending log begins immediately after the starter and has count zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
  NLAResolventTrueVectors NLARootOldPoleOneColumn

def seedArgs : List Assignment := [.literal 130802 0,.add 130800 0 130802,.add 130801 31 130802,
  .add 130803 17 130802,.add 130804 17 130802,.add 130805 17 130802,.add 130806 17 130802]
def coreWords : Program := [.literal 5 0 1,.add 4 106165 5 2,.halt]
def coreRead (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 5 0) 4 (s.registers 106165)}
def publishSeed : List Assignment := [.literal 131210 0,.literal 131211 1,.literal 131212 2,.literal 131213 6,
  .add 131200 130800 131210,.add 131201 131211 131210,.add 131202 130801 131210,
  .mul 131214 131213 131200,.add 131214 131214 131212,.add 130801 131202 131214,.add 130802 131210 131210,
  .add 31 130801 131210]
def seedBankCode := sequenceProgram (program seedArgs) (sequenceProgram coreWords
  (sequenceProgram appendCode (program publishSeed)))

theorem seed_bank_execute {n : ℕ} (D : SourceData n 1 1) (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 0=n) (free : s.indices 17+2*n≤s.indices 31)
    (q : D.Q=column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)))
    (v : D.S=column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)))
    (coreVal : D.F=core (s.registers 106165))
    (real : ∀ i : Fin n,star (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17) i)=
      NLAIndividualMatrixVector.readVector n s.memory (s.indices 17) i) :
    ∃ t f,execute seedBankCode t s=some f ∧ Halted seedBankCode f ∧ t≤36*n+100 ∧
      f.indices 131200=n ∧ f.indices 131201=1 ∧ f.indices 131202=s.indices 31 ∧
      f.indices 130801=recordBase n (s.indices 31) 1 ∧ f.indices 130802=0 ∧ f.indices 31=f.indices 130801 ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      storedTerm n (s.indices 31) f.memory=initialTerm D
        (fun i=>s.memory (s.indices 17+i.val)) (fun i=>s.memory (s.indices 17+i.val)) := by
  let m:=run seedArgs s
  let a:={m with pc:=0}
  let b:=coreRead a
  let c:={b with pc:=0}
  have ni:=program_correct seedArgs s pc
  have er : execute coreWords 2 a=some b:=by simp [a,b,coreRead,coreWords,execute,step]
  have hr : Halted coreWords b:=rfl
  have cm : c.memory=s.memory:=run_memory seedArgs s
  have cr : a.registers=s.registers:=run_reals seedArgs s
  have input : c.indices 130800=n ∧ c.indices 130801=s.indices 31 ∧ c.indices 130802=0 ∧
      c.indices 130803=s.indices 17 ∧ c.indices 130804=s.indices 17 ∧ c.indices 130805=s.indices 17 ∧ c.indices 130806=s.indices 17:=by
    simp [c,b,coreRead,a,m,seedArgs,run,applyAssignment,destination,value,Function.update,dim]
  obtain ⟨pn,pb,pk,pa,py,pu,pv⟩:=input
  have dst : recordBase (c.indices 130800) (c.indices 130801) (c.indices 130802)=s.indices 31:=by
    simp [recordBase,pb,pk]
  have away : SourcesAway (c.indices 130800) (recordBase (c.indices 130800) (c.indices 130801) (c.indices 130802)) c:=by
    rw [pn,pb,pk];simp only [recordBase,Nat.mul_zero,Nat.add_zero]
    exact ⟨Or.inl (by rwa [pa]),Or.inl (by rwa [py]),Or.inl (by rw [pu];omega),Or.inl (by rw [pv];omega)⟩
  obtain ⟨w,g,eg,hg,cg,packet,count,dimG,baseG,low⟩:=append_record c rfl away
  rw [dst,pn] at packet
  have recEq:=packet_term packet
  let e:={g with pc:=0}
  let f:=run publishSeed e
  have last:=program_correct publishSeed e rfl
  have out : f.indices 131200=n ∧ f.indices 131201=1 ∧ f.indices 131202=s.indices 31 ∧
      f.indices 130801=recordBase n (s.indices 31) 1 ∧ f.indices 130802=0 ∧ f.indices 31=f.indices 130801:=by
    simp [f,e,publishSeed,run,applyAssignment,destination,value,Function.update,dimG,baseG,pn,pb,recordBase]
  have fm : f.memory=g.memory:=run_memory publishSeed e
  have code3:=execute_sequence _ _ c g f w 12 eg hg last.1
  have code2:=execute_sequence _ _ a b _ 2 _ er hr code3
  have code1:=execute_sequence _ _ s m _ 7 _ ni.1 ni.2.1 code2
  obtain ⟨o1,o2,o3,o4,o5,o6⟩:=out
  refine ⟨_,_,code1,halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ last.2.1)),
    by rw [pn] at cg;omega,o1,o2,o3,o4,o5,o6,?_,?_⟩
  · intro x hx;exact (congrFun fm x).trans ((packet.memory x (Or.inl hx)).trans (congrFun cm x))
  · change storedTerm n (s.indices 31) f.memory=_
    rw [fm,recEq]
    have r4 : c.registers 4=s.registers 106165:=by simp [c,b,coreRead,cr]
    have r5 : c.registers 5=0:=by simp [c,b,coreRead]
    unfold inputTerm initialTerm
    simp only [r4,r5,pa,py,pu,pv,cm,q,v,coreVal,column,core,Matrix.of_apply]
    congr 1
    funext j
    exact (real j).symm

end NLARootBatch.Log.Pack
end

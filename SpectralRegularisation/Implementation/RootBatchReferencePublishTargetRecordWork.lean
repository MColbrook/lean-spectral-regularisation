module

public import SpectralRegularisation.Implementation.RootBatchReferenceOrdinalTableWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInspectTargetOffsetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
/-- A target-level record has four real words. Its fields are the acceptance
bit, first source rank, and the two grid coordinates. The level and window
offset determine its position. -/
def layTargetRecord:List Assignment:=[.literal 190550 0,.literal 190551 1,.add 190552 31 190550,
  .add 190553 190552 190551,.add 190554 190553 190551,.add 190555 190554 190551,.add 31 190555 190551,
  .add 190556 190544 190436,.add 190557 190544 190535]
def writeTargetRecord:Program:=[.read 190556 190556 1,.read 190557 190557 2,.write 190552 190557 3,.write 190553 190556 4,
  .write 190554 190440 5,.write 190555 190441 6,.halt]
def publishedRecord (a:MachineState):MachineState:=
  let l:=a.memory (a.indices 190556)
  let flag:=a.memory (a.indices 190557)
  let mem:=Function.update (Function.update (Function.update (Function.update a.memory (a.indices 190552) flag) (a.indices 190553) l) (a.indices 190554) (a.registers 190440)) (a.indices 190555) (a.registers 190441)
  {a with pc:=6,memory:=mem,registers:=Function.update (Function.update a.registers 190556 l) 190557 flag}
def publishTargetRecord:=sequenceProgram (program layTargetRecord) writeTargetRecord
structure TargetRecord (I:GridKey) (rank bit base:ℕ) (mem:ℕ→ℝ):Prop where
  accepted:mem base=(bit:ℝ)
  first:mem (base+1)=(rank:ℝ)
  xword:mem (base+2)=(I.1:ℝ)
  yword:mem (base+3)=(I.2:ℝ)

theorem publish_target_record (a:MachineState) (pc:a.pc=0) (I:GridKey)
    (rank bit:ℕ) (r:a.indices 190436=rank) (b:a.indices 190535=bit)
    (realRank:a.memory (a.indices 190544+rank)=(rank:ℝ)) (realBit:a.memory (a.indices 190544+bit)=(bit:ℝ))
    (x:a.registers 190440=(I.1:ℝ)) (y:a.registers 190441=(I.2:ℝ)):
    ∃ f,execute publishTargetRecord 16 a=some f ∧ Halted publishTargetRecord f ∧ f.indices 31=a.indices 31+4 ∧
      TargetRecord I rank bit (a.indices 31) f.memory ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+4≤z → f.memory z=a.memory z) ∧
      (∀ k,k≠31 → (k<190550 ∨ 190557<k) → f.indices k=a.indices k) ∧ ∀ k,k≠190556 → k≠190557 → f.registers k=a.registers k:=by
  obtain ⟨stage,hp,_⟩:=program_correct layTargetRecord a pc
  let e:={run layTargetRecord a with pc:=0}
  have go:execute writeTargetRecord 6 e=some (publishedRecord e):=by simp [writeTargetRecord,execute,step,publishedRecord,show e.pc=0 from rfl,Function.update_apply]
  have hf:Halted writeTargetRecord (publishedRecord e):=rfl
  have dim:e.indices 31=a.indices 31+4:=by simp [e,layTargetRecord,run,applyAssignment,destination,value]
  have addrs:e.indices 190552=a.indices 31 ∧ e.indices 190553=a.indices 31+1 ∧ e.indices 190554=a.indices 31+2 ∧ e.indices 190555=a.indices 31+3 ∧
      e.indices 190556=a.indices 190544+rank ∧ e.indices 190557=a.indices 190544+bit:=by
    simp [e,layTargetRecord,run,applyAssignment,destination,value,r,b,Nat.add_assoc]
  obtain ⟨a0,a1,a2,a3,a4,a5⟩:=addrs
  have em:e.memory=a.memory:=run_memory _ _
  have ex:e.registers 190440=(I.1:ℝ):=(congrFun (run_reals layTargetRecord a) _).trans x
  have ey:e.registers 190441=(I.2:ℝ):=(congrFun (run_reals layTargetRecord a) _).trans y
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ stage hp go,halted_sequence _ _ _ hf,dim,?_,?_,?_,?_⟩
  · constructor <;> change (publishedRecord e).memory _=_ <;> simp [publishedRecord,a0,a1,a2,a3,a4,a5,em,realRank,realBit,ex,ey,Function.update_apply] <;> omega
  · intro z cut;change (publishedRecord e).memory z=_
    have ne:z≠a.indices 31 ∧ z≠a.indices 31+1 ∧ z≠a.indices 31+2 ∧ z≠a.indices 31+3:=by omega
    simp [publishedRecord,a0,a1,a2,a3,Function.update_apply,ne,em]
  · intro k ne far
    have q:k≠190550 ∧ k≠190551 ∧ k≠190552 ∧ k≠190553 ∧ k≠190554 ∧ k≠190555 ∧ k≠190556 ∧ k≠190557:=by omega
    change e.indices k=_;simp [e,layTargetRecord,run,applyAssignment,destination,value,Function.update_apply,ne,q]
  · intro k q t;change (publishedRecord e).registers k=_
    simp [publishedRecord,Function.update_apply,q,t];exact congrFun (run_reals layTargetRecord a) k
end NLARootBatch.MomentGeometry
end

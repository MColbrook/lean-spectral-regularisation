module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTestCellCodeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllSourcePathsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def sourceTestAddresses (parent:Bool):List Assignment:=[
  .literal 190513 1,.literal 190514 2,.add 190515 190302 190513,.mul 190516 190515 190514,.mul 190516 185241 190516,
  .add 190516 190340 190516,.literal 190517 (if parent then 1 else 0),.sub 190517 190345 190517,
  .add 190516 190516 190517,.add 190517 190516 190515]
def readTestKeys:Program:=[.read 190440 190516 1,.read 190441 190517 2,.halt]
def loadSourceTestKeys (parent:Bool):=sequenceProgram (program (sourceTestAddresses parent)) readTestKeys

theorem load_source_test_keys {n T h:ℕ} (x:Fin n→ℂ) (parent:Bool) (i:Fin n)
    (a:MachineState) (pc:a.pc=0) (depth:a.indices 190302=T) (level:a.indices 190345=h)
    (ord:a.indices 185241=i.val) (fit:h≤T) (source:PathWords x T (a.indices 190340) a.memory i):
    let h':=if parent then h-1 else h
    let I:=sourceKey (cellWidth h') (x i)
    ∃ f,execute (loadSourceTestKeys parent) 13 a=some f ∧ Halted (loadSourceTestKeys parent) f ∧
      f.registers 190440=(I.1:ℝ) ∧ f.registers 190441=(I.2:ℝ) ∧ f.memory=a.memory ∧
      (∀ k,k<190513 ∨ 190517<k → f.indices k=a.indices k) ∧ ∀ k,k≠190440 → k≠190441 → f.registers k=a.registers k:=by
  intro h' I
  obtain ⟨run0,h0,_⟩:=program_correct (sourceTestAddresses parent) a pc
  let b:={run (sourceTestAddresses parent) a with pc:=0}
  have xptr:b.indices 190516=a.indices 190340+i.val*pathSize T+h':=by
    cases parent <;> simp [b,h',sourceTestAddresses,run,applyAssignment,destination,value,depth,level,ord,pathSize,Nat.mul_comm,Nat.add_assoc]
  have yptr:b.indices 190517=a.indices 190340+i.val*pathSize T+(T+1)+h':=by
    cases parent <;> simp [b,h',sourceTestAddresses,run,applyAssignment,destination,value,depth,level,ord,pathSize,Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  let f:={b with pc:=2,registers:=Function.update (Function.update b.registers 190440 (b.memory (b.indices 190516))) 190441 (b.memory (b.indices 190517))}
  have go:execute readTestKeys 2 b=some f:=by simp [readTestKeys,execute,step,f,show b.pc=0 from rfl]
  have stop:Halted readTestKeys f:=rfl
  have words:=source h' (by dsimp [h'];split <;> omega)
  have mem:b.memory=a.memory:=run_memory _ _
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ run0 h0 go,halted_sequence _ _ _ stop,?_,?_,mem,?_,?_⟩
  · change f.registers 190440=_;simp [f,xptr,mem,words.1,I]
  · change f.registers 190441=_;simp [f,yptr,mem,words.2,I]
  · intro k ok;change b.indices k=_
    have ne:k≠190513 ∧ k≠190514 ∧ k≠190515 ∧ k≠190516 ∧ k≠190517:=by omega
    simp [b,sourceTestAddresses,run,applyAssignment,destination,value,Function.update_apply,ne]
  · intro k r s;change f.registers k=_
    simpa [f,Function.update_apply,r,s] using congrFun (run_reals (sourceTestAddresses parent) a) k
end NLARootBatch.MomentGeometry
end

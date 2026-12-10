module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllSourcePathsWork
public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLAFastL1Record

def emitCellRecord:Program:=[
  .indexAdd 190347 190302 183048 1,.indexAdd 190348 190347 190347 2,.indexMul 190348 190348 181220 3,
  .indexAdd 190348 190348 190340 4,.indexAdd 190348 190348 190345 5,.read 190347 190348 6,
  .indexAdd 190348 190348 190347 7,.read 190348 190348 8,.indexLiteral 190349 3 9,
  .indexMul 190349 190349 181220 10,.indexAdd 190349 190346 190349 11,.write 190349 190347 12,
  .indexAdd 190349 190349 183048 13,.write 190349 190348 14,.indexAdd 190349 190349 183048 15,
  .indexToReal 190349 181220 16,.write 190349 190349 17,.halt]

def cellRowRecord (I:GridKey) (j:ℕ):Record:=mkRecord (I.1:ℝ) (I.2:ℝ) (j:ℝ)

def emittedCell (a:MachineState):MachineState:=
  let t:=a.indices 190302+a.indices 183048
  let j:=a.indices 181220
  let q:=(t+t)*j+a.indices 190340+a.indices 190345
  let B:=a.indices 190346+3*j
  let U:=a.indices 183048
  let x:=a.memory q
  let y:=a.memory (q+t)
  let i1:=Function.update a.indices 190347 t
  let i2:=Function.update (Function.update (Function.update (Function.update i1 190348 (t+t)) 190348 ((t+t)*j)) 190348 ((t+t)*j+a.indices 190340)) 190348 q
  let i3:=Function.update (Function.update (Function.update i2 190348 (q+t)) 190349 3) 190349 (3*j)
  let i4:=Function.update (Function.update (Function.update i3 190349 B) 190349 (B+U)) 190349 (B+U+U)
  let r1:=Function.update (Function.update (Function.update a.registers 190347 x) 190348 y) 190349 (j:ℝ)
  let m:=Function.update (Function.update (Function.update a.memory B x) (B+U) y) (B+U+U) (j:ℝ)
  {a with pc:=17,indices:=i4,registers:=r1,memory:=m}

theorem emit_cell_record (a:MachineState) (pc:a.pc=0) (one:a.indices 183048=1):
    let T:=a.indices 190302
    let h:=a.indices 190345
    let j:=a.indices 181220
    let path:=a.indices 190340+j*pathSize T
    let dst:=a.indices 190346+3*j
    ∃ f,execute emitCellRecord 17 a=some f ∧ Halted emitCellRecord f ∧
      f.memory dst=a.memory (path+h) ∧ f.memory (dst+1)=a.memory (path+(T+1)+h) ∧ f.memory (dst+2)=(j:ℝ) ∧
      (∀ y,y<dst ∨ dst+3≤y → f.memory y=a.memory y) ∧
      (∀ k,k<190347 ∨ 190349<k → f.indices k=a.indices k ∧ f.registers k=a.registers k):=by
  intro T h j path dst
  refine ⟨emittedCell a,?_,rfl,?_,?_,?_,?_,?_⟩
  · simp (config := { maxSteps := 1200000 }) [execute,step,emitCellRecord,emittedCell,pc,Function.update_apply]
  · change Function.update (Function.update (Function.update _ dst _) (dst+a.indices 183048) _) (dst+a.indices 183048+a.indices 183048) _ dst=_
    rw [one,Function.update_of_ne (show dst≠dst+1+1 by omega),Function.update_of_ne (show dst≠dst+1 by omega),Function.update_self]
    congr 1
    dsimp [path,T,h,j,pathSize];ring
  · change Function.update (Function.update (Function.update _ dst _) (dst+a.indices 183048) _) (dst+a.indices 183048+a.indices 183048) _ (dst+1)=_
    rw [one,Function.update_of_ne (show dst+1≠dst+1+1 by omega),Function.update_self]
    congr 1
    dsimp [path,T,h,j,pathSize];ring
  · simp [emittedCell,one,dst,j]
  · intro y out
    have n0:y≠dst:=by omega
    have n1:y≠dst+1:=by omega
    have n2:y≠dst+1+1:=by omega
    change Function.update (Function.update (Function.update _ dst _) (dst+a.indices 183048) _) (dst+a.indices 183048+a.indices 183048) _ y=_
    rw [one,Function.update_of_ne n2,Function.update_of_ne n1,Function.update_of_ne n0]
  · intro k outside
    simp [emittedCell,Function.update_apply,show k≠190347 by omega,show k≠190348 by omega,show k≠190349 by omega]
end NLARootBatch.MomentGeometry
end

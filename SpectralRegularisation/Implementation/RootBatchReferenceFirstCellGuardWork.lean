module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstCellRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def testRankCell:Program:=[
  .read 190495 190506 1,.read 190496 190507 2,.read 190508 190504 3,.read 190509 190505 4,
  .indexBranchLT 190501 190521 5 7,.branchEQ 190508 190495 6 7,.branchEQ 190509 190496 8 7,
  .indexLiteral 190510 1 9,.indexLiteral 190510 0 9,.halt]
def rankCellTestState (a:MachineState) (flag:ℕ):MachineState:=
  let r:=Function.update (Function.update (Function.update (Function.update a.registers 190495 (a.memory (a.indices 190506)))
    190496 (a.memory (a.indices 190507))) 190508 (a.memory (a.indices 190504))) 190509 (a.memory (a.indices 190505))
  {a with pc:=9,indices:=Function.update a.indices 190510 flag,registers:=r}

theorem test_rank_cell (a:MachineState) (pc:a.pc=0) (zero:a.indices 190501=0):
    let j:=a.indices 190521
    let X:=a.memory (a.indices 190506)
    let Y:=a.memory (a.indices 190507)
    let R:=a.memory (a.indices 190504)
    let S:=a.memory (a.indices 190505)
    ∃ u f,execute testRankCell u a=some f ∧ Halted testRankCell f ∧ u≤8 ∧
      f.registers 190495=X ∧ f.registers 190496=Y ∧ (f.indices 190510=1 ↔ j=0 ∨ R≠X ∨ S≠Y) ∧
      (f.indices 190510=0 ∨ f.indices 190510=1) ∧ f.memory=a.memory ∧
      (∀ k,k≠190510 → f.indices k=a.indices k) ∧ ∀ k,k∉[190495,190496,190508,190509] → f.registers k=a.registers k:=by
  intro j X Y R S
  have run:∃ u v,execute testRankCell u a=some (rankCellTestState a v) ∧ u≤8 ∧
      (v=1 ↔ j=0 ∨ R≠X ∨ S≠Y) ∧ (v=0 ∨ v=1):=by
    by_cases first:j=0
    · refine ⟨6,1,?_,by decide,by simp [first],by simp⟩
      change a.indices 190521=0 at first
      simp [testRankCell,execute,step,pc,zero,first,rankCellTestState,Function.update_apply]
    · have positive:0<a.indices 190521:=by change 0<j;omega
      by_cases xx:R=X
      · by_cases yy:S=Y
        · refine ⟨8,0,?_,by decide,by simp [first,xx,yy],by simp⟩
          change a.memory (a.indices 190504)=a.memory (a.indices 190506) at xx
          change a.memory (a.indices 190505)=a.memory (a.indices 190507) at yy
          simp [testRankCell,execute,step,pc,zero,positive,xx,yy,rankCellTestState,Function.update_apply]
        · refine ⟨8,1,?_,by decide,by simp [yy],by simp⟩
          change a.memory (a.indices 190504)=a.memory (a.indices 190506) at xx
          change a.memory (a.indices 190505)≠a.memory (a.indices 190507) at yy
          simp [testRankCell,execute,step,pc,zero,positive,xx,yy,rankCellTestState,Function.update_apply]
      · refine ⟨7,1,?_,by decide,by simp [xx],by simp⟩
        change a.memory (a.indices 190504)≠a.memory (a.indices 190506) at xx
        simp [testRankCell,execute,step,pc,zero,positive,xx,rankCellTestState,Function.update_apply]
  obtain ⟨u,v,ex,up,yes,binary⟩:=run
  refine ⟨_,_,ex,rfl,up,?_,?_,?_,?_,rfl,?_,?_⟩
  · simp [rankCellTestState,X]
  · simp [rankCellTestState,Y]
  · simpa [rankCellTestState] using yes
  · simpa [rankCellTestState] using binary
  · intro k ne;simp [rankCellTestState,Function.update_apply,ne]
  · intro k ok;simp at ok;simp [rankCellTestState,Function.update_apply,ok]
end NLARootBatch.MomentGeometry
end

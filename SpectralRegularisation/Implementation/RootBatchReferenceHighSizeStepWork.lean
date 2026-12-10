module

public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFiveFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def highSizeStep:Program:=[
  .indexLiteral 185156 5 1,.indexMul 185154 185156 181220 2,.indexAdd 185154 180013 185154 3,
  .indexLiteral 185155 1 4,.indexAdd 185154 185154 185155 5,.read 185152 185154 6,
  .indexAdd 185154 185154 185155 7,.read 185153 185154 8,.indexToReal 185151 185151 9,
  .branchLT 185151 185153 10 11,.add 185150 185150 185152 12,.copy 185150 185150 12,.halt]

def highSizeFinished (a:MachineState) (hi:Bool):MachineState:=
  let base:=a.indices 180013+5*a.indices 181220
  let active:=if hi then a.registers 185150+a.memory (base+1) else a.registers 185150
  let i1:=Function.update a.indices 185156 5
  let i2:=Function.update (Function.update i1 185154 (5*a.indices 181220)) 185154 base
  let i3:=Function.update (Function.update i2 185155 1) 185154 (base+1)
  let r1:=Function.update a.registers 185152 (a.memory (base+1))
  let r2:=Function.update (Function.update r1 185153 (a.memory (base+1+1))) 185151 (a.indices 185151:ℝ)
  {a with pc:=12,indices:=Function.update i3 185154 (base+1+1),registers:=Function.update r2 185150 active}

theorem high_size_step (a:MachineState) (pc:a.pc=0) (w b τ:ℕ)
    (width:a.memory (a.indices 180013+5*a.indices 181220+1)=(w:ℝ))
    (bits:a.memory (a.indices 180013+5*a.indices 181220+2)=(b:ℝ)) (tau:a.indices 185151=τ):
    ∃ f,execute highSizeStep 11 a=some f ∧ Halted highSizeStep f ∧ f.memory=a.memory ∧
      f.registers 185150=a.registers 185150+((if τ<b then w else 0:ℕ):ℝ) ∧
      (∀ k,k∉[185154,185155,185156] → f.indices k=a.indices k) ∧
      ∀ k,k<185150 ∨ 185153<k → f.registers k=a.registers k:=by
  classical
  let addr:=a.indices 180013+5*a.indices 181220
  have bits':a.memory (addr+1+1)=(b:ℝ):=bits
  have cmp:((a.indices 185151:ℕ):ℝ)<a.memory (addr+1+1) ↔ τ<b:=by rw [bits',tau];norm_cast
  by_cases branch:τ<b
  · refine ⟨highSizeFinished a true,?_,rfl,rfl,?_,?_,?_⟩
    · have yes:=cmp.mpr branch
      change (a.indices 185151:ℝ)<a.memory (a.indices 180013+5*a.indices 181220+1+1) at yes
      simp [execute,step,highSizeStep,highSizeFinished,pc,Function.update_apply,yes]
    · simp [highSizeFinished,width,branch]
    · intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      simp [highSizeFinished,Function.update_apply,hk.1,hk.2.1,hk.2.2]
    · intro k out;simp [highSizeFinished,Function.update_apply,show k≠185150 by omega,show k≠185151 by omega,
        show k≠185152 by omega,show k≠185153 by omega]
  · refine ⟨highSizeFinished a false,?_,rfl,rfl,?_,?_,?_⟩
    · have no:=mt cmp.mp branch
      change ¬(a.indices 185151:ℝ)<a.memory (a.indices 180013+5*a.indices 181220+1+1) at no
      simp [execute,step,highSizeStep,highSizeFinished,pc,Function.update_apply,no]
    · simp [highSizeFinished,branch]
    · intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      simp [highSizeFinished,Function.update_apply,hk.1,hk.2.1,hk.2.2]
    · intro k out;simp [highSizeFinished,Function.update_apply,show k≠185150 by omega,show k≠185151 by omega,
        show k≠185152 by omega,show k≠185153 by omega]
end NLARootBatch.MomentGeometry
end

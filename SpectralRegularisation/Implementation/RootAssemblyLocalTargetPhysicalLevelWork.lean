module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTaylorAxisWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation
def recoverGroupLevel:Program:=[
  .indexLiteral 193224 1681 1,.indexLiteral 193226 1 2,.indexLiteral 193172 0 3,
  .indexAdd 193223 191401 193172 4,.indexBranchLT 193223 193224 7 5,
  .indexSub 193223 193223 193224 6,.indexAdd 193172 193172 193226 4,.halt]
def oneLevel(a:MachineState):MachineState:={a with pc:=4,indices:=Function.update (Function.update a.indices 193223 (a.indices 193223-a.indices 193224)) 193172 (a.indices 193172+a.indices 193226)}
theorem recover_group_loop (rounds remainder:ℕ)(small:remainder<1681)(a:MachineState)(pc:a.pc=4)
    (width:a.indices 193224=1681)(one:a.indices 193226=1)(left:a.indices 193223=1681*rounds+remainder):
    ∃ f,execute recoverGroupLevel (3*rounds+1) a=some f ∧ Halted recoverGroupLevel f ∧
      f.indices 193172=a.indices 193172+rounds ∧ f.indices 193223=remainder ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,k≠193172 → k≠193223 → f.indices k=a.indices k:=by
  induction rounds generalizing a with
  | zero=>
    simp only [Nat.mul_zero,Nat.zero_add] at left ⊢
    have yes:a.indices 193223<a.indices 193224:=by omega
    refine ⟨{a with pc:=7},?_,rfl,by simp,left,rfl,rfl,fun _ _ _=>rfl⟩
    simp [recoverGroupLevel,execute,step,pc,yes]
  | succ m ih=>
    have no:¬a.indices 193223<a.indices 193224:=by omega
    have step3:execute recoverGroupLevel 3 a=some (oneLevel a):=by
      simp [oneLevel,recoverGroupLevel,execute,step,pc,no]
    obtain ⟨f,rest,hf,lev,rm,mem,reg,ix⟩:=ih (oneLevel a) rfl
      (by simpa [oneLevel] using width) (by simpa [oneLevel] using one)
      (by simp [oneLevel,width,left];omega)
    refine ⟨f,?_,hf,?_,rm,mem,reg,?_⟩
    · rw [show 3*(m+1)+1=3+(3*m+1) by omega,execute_add,step3];exact rest
    · simpa [oneLevel,one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using lev
    · intro k x y;exact (ix k x y).trans (by simp [oneLevel,Function.update_apply,x,y])
def levelInitial(a:MachineState):MachineState:=
  let f:=Function.update (Function.update (Function.update a.indices 193224 1681) 193226 1) 193172 0
  {a with pc:=4,indices:=Function.update f 193223 (a.indices 191401)}
theorem recover_group_level (a:MachineState)(pc:a.pc=0):
    let b:=a.indices 191401
    ∃ f,execute recoverGroupLevel (3*(b/1681)+5) a=some f ∧ Halted recoverGroupLevel f ∧
      f.indices 193172=b/1681 ∧ f.indices 193223=b%1681 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k∉[193172,193223,193224,193226] → f.indices k=a.indices k:=by
  intro b
  have init:execute recoverGroupLevel 4 a=some (levelInitial a):=by simp [recoverGroupLevel,levelInitial,execute,step,pc]
  have remain:(levelInitial a).indices 193223=1681*(b/1681)+b%1681:=by simp [levelInitial,b,Nat.div_add_mod]
  obtain ⟨f,go,hf,h,rest,mem,reg,idx⟩:=recover_group_loop (b/1681) (b%1681) (Nat.mod_lt _ (by decide)) (levelInitial a) rfl
    (by simp [levelInitial]) (by simp [levelInitial]) remain
  refine ⟨f,?_,hf,by simpa [levelInitial] using h,rest,mem,reg,?_⟩
  · rw [show 3*(b/1681)+5=4+(3*(b/1681)+1) by omega,execute_add,init];exact go
  · intro k safe;simp at safe
    exact (idx k (by tauto) (by tauto)).trans (by simp [levelInitial,Function.update_apply,safe])
end NLARootBatch.LocalTarget
end

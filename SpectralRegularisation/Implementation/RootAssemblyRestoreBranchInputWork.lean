module

public import SpectralRegularisation.Implementation.RootAssemblyProtectedPilotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateEntry NLARootAssemblyPrivateTransfer NLARealRegisterFrames

def branchInputArgs:List Assignment:=[.literal 3 0,.literal 7 1,.literal 8 4,
  .add 6 0 3,.add 5 0 7,.add (bank 1 0) (bank 0 0) 3,.add 0 5 3,.literal 4 0]

def branchInput:=sequenceProgram (program branchInputArgs) transfer

theorem restore_branch_input {n:ℕ} (A:CMatrix n) (δ:ℝ) {s phys:MachineState}
    (dim:s.indices 0=n) (sim:Sim 0 (NLALiteralInputCopy.length n) (initialState n A δ).memory {s with pc:=0} {phys with pc:=0})
    (clean:Clean 1 (NLALiteralInputCopy.length n) phys):
    let a:=NLALiteralInputCopy.length n
    ∃ f,execute branchInput (branchInputArgs.length+1+(6*a+3)) {phys with pc:=0}=some f ∧
      Halted branchInput f ∧ Sim 1 (a+1) f.memory (initialState n A δ) {f with pc:=0} ∧
      ∀ k,f.indices (bank 0 k)=s.indices k:=by
  intro a
  let g:=run branchInputArgs {phys with pc:=0}
  have ex:=program_correct branchInputArgs {phys with pc:=0} rfl
  have d0:phys.indices (bank 0 0)=n:=(sim.idx 0).trans dim
  have off:phys.indices 0=a:=sim.offset
  have stride:phys.indices 2=4:=sim.stride
  have bg:g.indices 4=0 ∧ g.indices 5=a+1 ∧ g.indices 6=a ∧ g.indices 7=1 ∧ g.indices 8=4 ∧
      g.indices 0=a+1 ∧ g.indices 2=4 ∧ g.indices (bank 1 0)=n:=by
    simp [g,branchInputArgs,run,applyAssignment,destination,value,bank] at d0 ⊢
    simp_all
  obtain ⟨src,dst,count,ss,ds,base,st,bn⟩:=bg
  have gm:g.memory=phys.memory:=run_memory _ _
  have gr:g.registers=phys.registers:=run_reals _ _
  obtain ⟨out,tx,halt,word,frame,idx,regs⟩:=copied a 0 (a+1) 1 4 g src dst count ss ds (by decide)
    (by intro j hj k hk;omega)
  let f:=relocateState (program branchInputArgs).length out
  have zero:=execute_keeps_index transfer 0 _ {g with pc:=0} out (by unfold programKeepsIndex;decide) tx
  have two:=execute_keeps_index transfer 2 _ {g with pc:=0} out (by unfold programKeepsIndex;decide) tx
  have get (k:ℕ) (big:32≤k) (ne:k≠bank 1 0):g.indices k=phys.indices k:=by
    apply run_index_outside
    simp [branchInputArgs,destination,ne,Ne.symm ne];omega
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ ex.1 ex.2.1 tx,halted_sequence _ _ _ halt,⟨rfl,zero.trans base,two.trans st,?_,?_,?_,fun _ _=>rfl⟩,?_⟩
  · intro k
    have re:out.registers (bank 1 k)=0:=(regs _ (by unfold bank;omega)).trans ((congrFun gr _).trans (clean.reals k))
    exact re
  · intro k
    change out.indices (bank 1 k)=(initialState n A δ).indices k
    rw [idx _ (by unfold bank;omega)]
    cases k with
    | zero=>simpa [initialState] using bn
    | succ k=>
      rw [get _ (by unfold bank;omega) (by unfold bank;simp <;> omega),clean.indices]
      simp [initialState]
  · intro i
    change out.memory (a+1+4*i)=(initialState n A δ).memory i
    by_cases lt:i<a
    · have source:phys.memory i=(initialState n A δ).memory i:=sim.outside _ (by intro j;omega)
      simpa only [Nat.mul_one,Nat.zero_add,Nat.mul_comm i 4,gm,source] using word i lt
    · rw [frame _ (by intro j hj;omega),gm]
      have cu:phys.memory (a+1+4*i)=0:=clean.memory i
      rw [cu];exact (NLALiteralInputCopy.initial_beyond n A δ _ (by omega)).symm
  · intro k
    change out.indices (bank 0 k)=s.indices k
    rw [idx _ (by unfold bank;omega),get _ (by unfold bank;omega) (otherBank 0 1 (by decide) k 0)]
    exact sim.idx k
end NLARootAssemblyPrivateDescent
end

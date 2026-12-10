module

public import SpectralRegularisation.Implementation.RootAssemblyForwardTransferWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnDecodeWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivatizeOriginalTraceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateEntry NLARootAssemblyPrivateTransfer NLARootAssemblyPrivateReturn

def emitBranchArgs:List Assignment:=[.literal 3 0,.add 4 0 3,.literal 5 0,.literal 7 4,.literal 8 1,
  .mul 6 (bank 0 0) (bank 0 0),.literal 11 6,.mul 6 6 11,.add 6 6 (bank 0 0),.add 6 6 (bank 0 0)]

def emitBranch:=sequenceProgram (program emitBranchArgs) transfer

/-- Decode an arbitrary completed second-lane computation by copying every
word of its public E, eigenvalues, basis and inverse to the actual output ABI. -/
theorem emit_branch_public {n a:ℕ} {raw phys:MachineState} {old:ℕ→ℝ}
    (dim:phys.indices (bank 0 0)=n) (sim:Sim 1 (a+1) old raw phys):
    ∃ f,execute emitBranch (emitBranchArgs.length+1+(6*words n+3)) {phys with pc:=0}=some f ∧
      Halted emitBranch f ∧ decodeOutput n f.memory=decodeOutput n raw.memory:=by
  let g:=run emitBranchArgs {phys with pc:=0}
  have ex:=program_correct emitBranchArgs {phys with pc:=0} rfl
  have off:=sim.offset
  have vals:g.indices 4=a+1 ∧ g.indices 5=0 ∧ g.indices 6=words n ∧ g.indices 7=4 ∧ g.indices 8=1:=by
    simp [g,emitBranchArgs,run,applyAssignment,destination,value,bank,words] at dim ⊢
    simp [dim,off];omega
  obtain ⟨src,dst,ct,ss,ds⟩:=vals
  obtain ⟨f,tx,hh,word,_,_,_⟩:=copied_forward (words n) (a+1) 0 4 1 g src dst ct ss ds (by decide)
    (by intro j hj k hk;omega)
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex.1 ex.2.1 tx,halted_sequence _ _ _ hh,?_⟩
  apply decoded_words
  intro i hi
  change f.memory i=raw.memory i
  have mem:g.memory=phys.memory:=run_memory _ _
  have ff:=word i hi
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_comm i 4,mem] at ff
  exact ff.trans (sim.memory i)
end NLARootAssemblyPrivateDescent
end

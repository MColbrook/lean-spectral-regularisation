module


public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorOutputWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateTransferWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyPrivateTransfer

def valueArgs:List Assignment:=[
  .literal 7 4,.literal 8 1,.literal 9 2,
  .mul 5 30 30,.mul 5 5 9,.mul 6 30 9,
  .add 4 parentSlot 5,.mul 4 4 7,.add 4 4 0,.add 4 4 0]
def storeValues:=sequenceProgram (program valueArgs) transfer

theorem prepared_values (s:MachineState):
    let g:=run valueArgs {s with pc:=0}
    let n:=s.indices 30
    g.indices 4=s.indices 0+s.indices 0+4*(s.indices parentSlot+2*(n*n)) ∧ g.indices 5=2*(n*n) ∧
    g.indices 6=2*n ∧ g.indices 7=4 ∧ g.indices 8=1:=by
  simp [valueArgs,run,applyAssignment,destination,value,parentSlot,NLALiteralMemoryShift.bank,NLARootAssemblyPrivateArena.bank]
  omega

theorem output_values (n:ℕ) (s:MachineState) (nn:s.indices 30=n) (k:s.indices 0=NLALiteralInputCopy.length n) :
    let dst:=2*(n*n)
    let src:=s.indices 0+s.indices 0+4*(s.indices parentSlot+dst)
    ∃ f,execute storeValues (12*n+14) {s with pc:=0}=some f ∧ Halted storeValues f ∧
      (∀ j,j<2*n → f.memory (dst+j)=s.memory (src+4*j)) ∧
      (∀ j,j<dst ∨ dst+2*n≤j → f.memory j=s.memory j):=by
  intro dst src
  let g:=run valueArgs {s with pc:=0}
  obtain ⟨xp,yp,c,ss,ds⟩:=prepared_values s
  rw [nn] at xp yp c
  have cfg:=program_correct valueArgs {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  have fit:dst+2*n≤src:=by
    dsimp [src,dst];rw [k];unfold NLALiteralInputCopy.length
    have sq:n≤n*n:=by simpa using Nat.le_mul_self n
    omega
  obtain ⟨f,ef,hf,data,frame,_,_⟩:=copied (2*n) src dst 4 1 g xp yp c ss ds (by decide)
    (by intro i hi j hj;omega)
  have both:=execute_sequence (program valueArgs) transfer {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ef
  refine ⟨_,?_,halted_sequence _ _ _ hf,?_,?_⟩
  · have size:valueArgs.length=10:=rfl
    change execute (sequenceProgram (program valueArgs) transfer) (12*n+14) {s with pc:=0}=some _
    rw [size] at both
    exact (show 10+1+(6*(2*n)+3)=12*n+14 by omega) ▸ both
  · intro j hj
    change f.memory (dst+j)=s.memory (src+4*j)
    simpa [gm,Nat.mul_comm] using data j hj
  · intro j region
    exact (frame j (by intro i hi;omega)).trans (congrFun gm j)

end NLARootAssemblyPublicError
end

module


public import SpectralRegularisation.Implementation.RootAssemblyPublicEigenvalueCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyPrivateTransfer

/-- Copy the spectrum and both full bases as one contiguous public stream.
The private view's four-word stride is removed by the ordinary transfer loop. -/
def tailArgs:List Assignment:=valueArgs++[.mul 10 5 9,.add 6 6 10]
def storeTail:=sequenceProgram (program tailArgs) transfer

theorem prepared_tail (s:MachineState):
    let g:=run tailArgs {s with pc:=0}
    let n:=s.indices 30
    g.indices 4=s.indices 0+s.indices 0+4*(s.indices parentSlot+2*(n*n)) ∧ g.indices 5=2*(n*n) ∧
    g.indices 6=2*n+4*(n*n) ∧ g.indices 7=4 ∧ g.indices 8=1:=by
  simp [tailArgs,valueArgs,run,applyAssignment,destination,value,parentSlot,NLALiteralMemoryShift.bank,NLARootAssemblyPrivateArena.bank]
  omega

theorem output_tail (n:ℕ) (s:MachineState) (nn:s.indices 30=n) (k:s.indices 0=NLALiteralInputCopy.length n) :
    let dst:=2*(n*n)
    let src:=s.indices 0+s.indices 0+4*(s.indices parentSlot+dst)
    let count:=2*n+4*(n*n)
    ∃ f,execute storeTail (6*count+16) {s with pc:=0}=some f ∧ Halted storeTail f ∧
      (∀ j,j<count → f.memory (dst+j)=s.memory (src+4*j)) ∧
      (∀ j,j<dst ∨ dst+count≤j → f.memory j=s.memory j):=by
  intro dst src count
  let g:=run tailArgs {s with pc:=0}
  obtain ⟨xp,yp,c,ss,ds⟩:=prepared_tail s
  rw [nn] at xp yp c
  have cfg:=program_correct tailArgs {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  have fit:dst+count≤src:=by
    dsimp [src,dst,count];rw [k];unfold NLALiteralInputCopy.length
    have sq:n≤n*n:=by simpa using Nat.le_mul_self n
    omega
  obtain ⟨f,ef,hf,data,frame,_,_⟩:=copied count src dst 4 1 g xp yp c ss ds (by decide)
    (by intro i hi j hj;omega)
  have both:=execute_sequence (program tailArgs) transfer {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ef
  refine ⟨_,?_,halted_sequence _ _ _ hf,?_,?_⟩
  · have size:tailArgs.length=12:=rfl
    change execute (sequenceProgram (program tailArgs) transfer) (6*count+16) {s with pc:=0}=some _
    rw [size] at both
    exact (show 12+1+(6*count+3)=6*count+16 by omega) ▸ both
  · intro j hj
    change f.memory (dst+j)=s.memory (src+4*j)
    simpa [gm,Nat.mul_comm] using data j hj
  · intro j region
    exact (frame j (by intro i hi;omega)).trans (congrFun gm j)

end NLARootAssemblyPublicError
end

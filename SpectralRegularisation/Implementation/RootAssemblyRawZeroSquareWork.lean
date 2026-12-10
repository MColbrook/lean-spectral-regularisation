module


public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.RootAssemblyWindowAllocationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def clearArgs : List Assignment := [.literal 40 0,.literal 41 2,.add 16 150149 40,
  .mul 0 150082 150082,.mul 0 41 0]
def clearSquare := sequenceProgram (program clearArgs) NLAZeroWordArray.zeroProgram

/-- Zero the allocated matrix with the existing ordinary real-word writer.
All real registers from 1 upwards survive this operation. -/
theorem clear_square (s:MachineState) :
    let n:=s.indices 150082
    let dest:=s.indices 150149
    ∃ t f,execute clearSquare t {s with pc:=0}=some f ∧ Halted clearSquare f ∧ t≤8*(n*n)+11 ∧
      (∀ i j:Fin n,∀ b,b<2 → f.memory (dest+2*(i.val*n+j.val)+b)=0) ∧
      (∀ j,j<dest ∨ dest+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧
      (∀ j,1≤j → f.registers j=s.registers j):=by
  intro n dest
  let a:=run clearArgs {s with pc:=0}
  have cfg:=program_correct clearArgs {s with pc:=0} rfl
  have data:a.indices 0=2*(n*n) ∧ a.indices 16=dest:=by
    simp [a,n,dest,clearArgs,run,applyAssignment,destination,value]
  obtain ⟨t,f,ex,hf,_,zero,frame,_,idx,reg,time⟩:=NLAZeroWordArray.zeroProgram_correct (2*(n*n))
    dest {a with pc:=0} rfl data.1 data.2
  have full:=execute_sequence _ _ {s with pc:=0} a f _ _ cfg.1 cfg.2.1 ex
  have am:a.memory=s.memory:=run_memory _ _
  have ar:a.registers=s.registers:=run_reals _ _
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,fun j hj=>(frame j hj).trans (congrFun am _),?_,?_⟩
  · have size:clearArgs.length=5:=rfl
    change clearArgs.length+1+t≤8*(n*n)+11
    omega
  · intro i j b hb
    have low:=NLARootAssemblyRowCopyFrame.source_lane_lt (k:=n) (stride:=n) (le_refl n)
      i.val j.val b i.isLt j.isLt hb
    rw [show n*(2*n)=2*(n*n) by ring] at low
    change f.memory (dest+2*(i.val*n+j.val)+b)=0
    simpa only [Nat.add_assoc] using zero _ low
  · intro j hj
    have unchanged:a.indices j=s.indices j:=by apply run_index_outside;simp [clearArgs,destination];omega
    exact (idx j (by omega)).trans unchanged
  · intro j hj
    exact (reg j hj).trans (congrFun ar _)

end NLARootAssemblyBasisWrite
end

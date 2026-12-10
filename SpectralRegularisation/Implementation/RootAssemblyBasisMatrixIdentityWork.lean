module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.RootSeedIdentityExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def identityArgs (q:ℕ):List Assignment:=[.literal 40 0,.add 0 150082 40,.add 16 q 40]
def identityAt (q:ℕ):=sequenceProgram (program (identityArgs q)) NLARootSeedIdentityMachine.identityProgram

/-- Write the exact identity matrix used to make every diagonal divisor one. -/
theorem identity_at (q:ℕ) (s:MachineState) (qHi:60600≤q):
    let n:=s.indices 150082
    let a:=s.indices q
    ∃ t f,execute (identityAt q) t {s with pc:=0}=some f ∧ Halted (identityAt q) f ∧
      t≤6*(n*n)+4*n+36 ∧ readMatrix f.memory a n=1 ∧
      (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,60600≤j → f.indices j=s.indices j) ∧ (∀ j,10≤j → f.registers j=s.registers j):=by
  intro n a
  let g:=run (identityArgs q) {s with pc:=0}
  have cfg:=program_correct (identityArgs q) {s with pc:=0} rfl
  have data:g.indices 0=n ∧ g.indices 16=a:=by
    simp [g,n,a,identityArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  obtain ⟨t,f,ex,hf,time,out⟩:=NLARootSeedIdentityMachine.identityProgram_correct {g with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  have matrix:NLARootSeedKrylovWordBridge.matrixWords n a f.memory=1:=by
    have raw:NLARootSeedKrylovWordBridge.matrixWords (g.indices 0) (g.indices 16) f.memory=1:=out.matrix
    rw [data.1,data.2] at raw
    exact raw
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have size:(identityArgs q).length=3:=rfl
    change 3+1+t≤6*(n*n)+4*n+36
    change t≤6*g.indices 0*g.indices 0+4*g.indices 0+32 at time
    rw [data.1,Nat.mul_assoc] at time
    omega
  · ext i j
    change readMatrix f.memory a n i j=_
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    exact congrFun (congrFun matrix i) j
  · intro j hj
    exact (out.outside j (by simpa only [data.1,data.2] using hj)).trans (congrFun gm _)
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [identityArgs,destination];omega
    exact (out.indices j hj).trans unchanged
  · intro j hj
    exact (out.reals j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end

module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairAddressWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def gapArgs : List Assignment :=
  [.literal 93 0,.literal 92 1,.add 91 95 93,.add 94 0 93,.literal 98 2,.mul 98 98 96,
   .add 98 40 98,.add 99 42 96,.add 100 98 92]
def retainedPoint : Program := [.literal 0 64 1,.literal 1 0 2,.read 8 98 3,.read 9 100 4,.halt]
def gapStart := sequenceProgram (program gapArgs) retainedPoint

structure GapHeader (s f : MachineState) : Prop where
  ia : f.indices 91=s.indices 95
  one : f.indices 92=1
  zero : f.indices 93=0
  n : f.indices 94=s.indices 0
  write : f.indices 99=s.indices 42+s.indices 96
  ix : ∀ j,j<91 ∨ j=95 ∨ j=96 ∨ j=97 ∨ 101≤j → f.indices j=s.indices j
  score : f.registers 0=64
  tax : f.registers 1=0
  x : f.registers 8=s.memory (s.indices 40+2*s.indices 96)
  y : f.registers 9=s.memory (s.indices 40+2*s.indices 96+1)
  reals : ∀ j,10≤j → f.registers j=s.registers j
  mem : f.memory=s.memory

theorem gap_start (s : MachineState) :
    ∃ f,execute gapStart 14 {s with pc:=0}=some f ∧ Halted gapStart f ∧ GapHeader s f := by
  let g:=run gapArgs {s with pc:=0}
  have start:=program_correct gapArgs {s with pc:=0} rfl
  let f:={g with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update g.registers 0 64) 1 0) 8 (g.memory (g.indices 98))) 9 (g.memory (g.indices 100))}
  have ev : execute retainedPoint 4 {g with pc:=0}=some f:=by simp [execute,step,retainedPoint,f]
  have hv : Halted retainedPoint f:=rfl
  have both:=execute_sequence (program gapArgs) retainedPoint {s with pc:=0} g f gapArgs.length 4 start.1 start.2.1 ev
  refine ⟨_,both,halted_sequence _ _ _ hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _⟩
  all_goals try solve | simp [relocateState,f,g,gapArgs,run,applyAssignment,destination,value,Nat.mul_comm]
  · intro j hj
    apply run_index_outside gapArgs {s with pc:=0} j
    simp [gapArgs,destination];omega
  · intro j hj
    change f.registers j=_
    simp [f,g,show j≠0 by omega,show j≠1 by omega,show j≠8 by omega,show j≠9 by omega,run_reals]

end NLARootAssemblyGridRadius
end

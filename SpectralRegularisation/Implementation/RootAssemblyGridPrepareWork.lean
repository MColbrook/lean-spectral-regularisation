module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairAddressWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def prepareAddresses : List Assignment :=
  [.literal 48 0,.literal 49 0,.literal 50 0,.add 46 0 48,.add 45 114013 48,
   .sub 44 0 114013,.mul 47 44 45,.add 43 31 48,.mul 51 45 45,.add 51 51 51,
   .add 41 150100 51,.literal 51 256,.mul 17 46 51,.add 11 47 48,.add 16 43 48]

def scaling : Program := [.literal 39 1048576 1,.indexToReal 40 46 2,
  .mul 40 39 40 3,.div 40 90000 40 4,.halt]

def prepare := sequenceProgram (program prepareAddresses) scaling

def scaled (s : MachineState) : MachineState where
  pc:=4
  indices:=s.indices
  memory:=s.memory
  registers:=Function.update (Function.update s.registers 39 1048576) 40
    (s.registers 90000/(1048576*(s.indices 46:ℝ)))

theorem scaled_run (s : MachineState) (hn : 0<s.indices 46) :
    execute scaling 4 {s with pc:=0}=some (scaled s) ∧ Halted scaling (scaled s) := by
  constructor
  · have nz : (1048576:ℝ)*(s.indices 46:ℝ)≠0:=by positivity
    simp [execute,step,scaling,scaled,nz]
  · rfl

structure Prepared (s f : MachineState) : Prop where
  n : f.indices 46=s.indices 0
  ell : f.indices 45=s.indices 114013
  p : f.indices 44=s.indices 0-s.indices 114013
  size : f.indices 47=(s.indices 0-s.indices 114013)*s.indices 114013
  i0 : f.indices 49=0
  j0 : f.indices 50=0
  k0 : f.indices 48=0
  childValues : f.indices 41=s.indices 150100+2*(s.indices 114013*s.indices 114013)
  base : f.indices 43=s.indices 31
  vbase : f.indices 40=s.indices 40
  rbase : f.indices 42=s.indices 42
  gridSize : f.indices 11=f.indices 47
  gridBase : f.indices 16=f.indices 43
  gridSide : f.indices 17=256*s.indices 0
  gamma : f.registers 40=s.registers 90000/(1048576*(s.indices 0:ℝ))
  mem : f.memory=s.memory
  frame : ∀ j,73≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j

theorem prepare_run (s : MachineState) (hn : 0<s.indices 0) :
    ∃ f,execute prepare 20 {s with pc:=0}=some f ∧ Halted prepare f ∧ Prepared s f := by
  let g:=run prepareAddresses {s with pc:=0}
  have start:=program_correct prepareAddresses {s with pc:=0} rfl
  have gn : g.indices 46=s.indices 0:=by simp [g,prepareAddresses,run,applyAssignment,destination,value]
  obtain ⟨ex,h⟩:=scaled_run g (by rw [gn];exact hn)
  have both:=execute_sequence (program prepareAddresses) scaling {s with pc:=0} g (scaled g)
    prepareAddresses.length 4 start.1 start.2.1 ex
  refine ⟨_,both,halted_sequence _ _ _ h,gn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,?_⟩
  all_goals try solve | simp [relocateState,scaled,g,prepareAddresses,run,applyAssignment,destination,value,two_mul,Nat.mul_comm]
  intro j hj
  constructor
  · apply run_index_outside prepareAddresses {s with pc:=0} j
    simp [prepareAddresses,destination];omega
  · change (scaled g).registers j=_
    simp [scaled,show j≠39 by omega,show j≠40 by omega,g,run_reals]

end NLARootAssemblyGridBuild
end

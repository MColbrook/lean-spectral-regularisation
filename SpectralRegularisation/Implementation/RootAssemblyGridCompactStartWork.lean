module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairAddressWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridCompact
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def compactArgs : List Assignment :=
  [.literal 102 0,.literal 107 1,.literal 108 2,.literal 109 0,.add 103 0 102,.add 104 120004 102,
   .add 105 114011 102,.add 106 31 102,.add 40 31 102,.mul 110 0 108,.add 31 31 110]
def cutCode : Program := [.mul 10 114001 114001 1,.halt]
def compactStart := sequenceProgram (program compactArgs) cutCode

structure Header (s f : MachineState) : Prop where
  ctr : f.indices 102=0
  one : f.indices 107=1
  two : f.indices 108=2
  count : f.indices 109=0
  n : f.indices 103=s.indices 0
  old : f.indices 104=s.indices 120004
  score : f.indices 105=s.indices 114011
  dest : f.indices 106=s.indices 31
  data : f.indices 40=s.indices 31
  free : f.indices 31=s.indices 31+2*s.indices 0
  ix : ∀ j,j≠31 → j≠40 → (j<102 ∨ 111≤j) → f.indices j=s.indices j
  reals : ∀ j,j≠10 → f.registers j=s.registers j
  threshold : f.registers 10=(s.registers 114001)^2
  mem : f.memory=s.memory

theorem compact_start (s : MachineState) :
    ∃ f,execute compactStart 13 {s with pc:=0}=some f ∧ Halted compactStart f ∧ Header s f := by
  let g:=run compactArgs {s with pc:=0}
  have start:=program_correct compactArgs {s with pc:=0} rfl
  let f:={g with pc:=1,registers:=Function.update g.registers 10 (g.registers 114001*g.registers 114001)}
  have ex : execute cutCode 1 {g with pc:=0}=some f:=rfl
  have hf : Halted cutCode f:=rfl
  have both:=execute_sequence (program compactArgs) cutCode {s with pc:=0} g f compactArgs.length 1 start.1 start.2.1 ex
  refine ⟨_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _⟩
  all_goals try solve | simp [relocateState,f,g,compactArgs,run,applyAssignment,destination,value,pow_two,Nat.mul_comm]
  · intro j a b h
    apply run_index_outside compactArgs {s with pc:=0} j
    simp [compactArgs,destination];omega
  · intro j hj
    change f.registers j=_;simp [f,g,hj,run_reals]

end NLARootAssemblyGridCompact
end

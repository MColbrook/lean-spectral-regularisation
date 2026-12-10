module

public import SpectralRegularisation.Implementation.RootBatchWeightedOutputRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLANaturalIndexCode

def addCoordArgs : List Assignment := [.literal 132610 1,.add 132611 132752 132752,.add 0 132797 132611,
  .add 1 0 132610,.add 2 132790 132611,.add 3 2 132610]
def sumCoordinate (s : MachineState) := s.indices 132797+2*s.indices 132752
def termCoordinate (s : MachineState) := s.indices 132790+2*s.indices 132752
def pairAdd : Program := [.read 0 0 1,.read 1 1 2,.read 2 2 3,.read 3 3 4,
  .add 4 0 2 5,.add 5 1 3 6,.write 0 4 7,.write 1 5 8,.halt]
def sourceComponent (s : MachineState) (k : ℕ) := s.memory (s.indices k)
def sumRead (s : MachineState) : ℂ:=⟨sourceComponent s 0+sourceComponent s 2,sourceComponent s 1+sourceComponent s 3⟩
def sumLoaded (s : MachineState) : MachineState :=
  {s with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update s.registers
    0 (sourceComponent s 0)) 1 (sourceComponent s 1)) 2 (sourceComponent s 2)) 3 (sourceComponent s 3)}
def sumWritten (s : MachineState) : MachineState :=
  {sumLoaded s with
    pc:=8
    registers:=Function.update (Function.update (sumLoaded s).registers 4 (sumRead s).re) 5 (sumRead s).im
    memory:=Function.update (Function.update s.memory (s.indices 0) (sumRead s).re) (s.indices 1) (sumRead s).im}
def addGroupRow := sequenceProgram (program addCoordArgs) pairAdd

theorem add_group_row (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute addGroupRow 15 a=some f ∧ Halted addGroupRow f ∧
      complexWord f.memory (sumCoordinate a)=complexWord a.memory (sumCoordinate a)+complexWord a.memory (termCoordinate a) ∧
      (∀ x,x≠sumCoordinate a → x≠sumCoordinate a+1 → f.memory x=a.memory x) := by
  obtain ⟨go,hh,_⟩:=program_correct addCoordArgs a pc
  let c:={run addCoordArgs a with pc:=0}
  have addresses : c.indices 0=sumCoordinate a ∧ c.indices 1=sumCoordinate a+1 ∧
      c.indices 2=termCoordinate a ∧ c.indices 3=termCoordinate a+1:=by
    simp [c,addCoordArgs,run,applyAssignment,destination,value,sumCoordinate,termCoordinate,two_mul]
  obtain ⟨d,e,u,v⟩:=addresses
  have mem : c.memory=a.memory:=run_memory _ _
  have ex : execute pairAdd 8 c=some (sumWritten c):=by
    simp [execute,step,pairAdd,sumWritten,sumLoaded,sumRead,sourceComponent,c]
  have done : Halted pairAdd (sumWritten c):=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ done,?_,?_⟩
  · change complexWord (sumWritten c).memory _=_
    apply Complex.ext <;> simp [complexWord,sumWritten,sumRead,sourceComponent,d,e,u,v,mem]
  · intro x h1 h2;change (sumWritten c).memory x=_
    simp [sumWritten,d,e,Function.update_of_ne h1,Function.update_of_ne h2,mem]

theorem add_group_indices {a f : MachineState} {t : ℕ} (ex : execute addGroupRow t a=some f) :
    ∀ q : ℕ,132700≤q → f.indices q=a.indices q := by
  apply execute_keeps_large_indices _ _ _ _ _ _ ex;unfold programIndexWritesBelow;decide +kernel
end NLARootBatch.Packed
end

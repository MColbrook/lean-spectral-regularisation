module

public import SpectralRegularisation.Implementation.RootBatchMomentIndexedCellArgumentsWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def integerCellArguments : List Assignment := [
  .literal 185216 0,.literal 185217 1,.literal 185218 2,
  .mul 185210 185200 185208,.add 185210 185210 185207,
  .mul 185210 185210 185218,.add 185211 185201 185210,.add 185212 185211 185217,
  .mul 185213 185205 185203,.add 185213 185213 185206,.add 185214 185204 185213,
  .mul 185219 185202 185203,.add 185215 185214 185219]
def integerCellDestination (a : MachineState) (imag : Bool) : ℕ :=
  a.indices 185204+(a.indices 185205*a.indices 185203+a.indices 185206)+
    (if imag then a.indices 185202*a.indices 185203 else 0)
def integerCellCopy : Program := [.read 185220 185211 1,.read 185221 185212 2,
  .write 185214 185220 3,.write 185215 185221 4,.halt]
def afterIntegerCellCopy (a : MachineState) : MachineState :=
  {a with
    pc:=4
    registers:=Function.update (Function.update a.registers 185220 (a.memory (a.indices 185211)))
      185221 (a.memory (a.indices 185212))
    memory:=Function.update (Function.update a.memory (a.indices 185214) (a.memory (a.indices 185211)))
      (a.indices 185215) (a.memory (a.indices 185212))}
def integerIndexedCell := sequenceProgram (program integerCellArguments) integerCellCopy
theorem integer_cell_copy (a : MachineState) (pc : a.pc=0) :
    execute integerCellCopy 4 a=some (afterIntegerCellCopy a) ∧
    Halted integerCellCopy (afterIntegerCellCopy a) := by
  constructor
  · simp [execute,step,integerCellCopy,afterIntegerCellCopy,pc]
  · rfl
/-- Copy interleaved signed integers into separate planes without rounding. -/
theorem integer_indexed_cell (a : MachineState) (pc : a.pc=0)
    (positive : 0<a.indices 185202*a.indices 185203) :
    ∃ f,execute integerIndexedCell 18 a=some f ∧ Halted integerIndexedCell f ∧
      (∀ imag : Bool,f.memory (integerCellDestination a imag)=
        a.memory (momentCellSource a+(if imag then 1 else 0))) ∧
      (∀ x,x≠integerCellDestination a false → x≠integerCellDestination a true → f.memory x=a.memory x) ∧
      (∀ k,k<185210 ∨ 185220≤k → f.indices k=a.indices k) ∧
      (∀ k,k<185220 ∨ 185222≤k → f.registers k=a.registers k) := by
  obtain ⟨setup,setupHalt,_⟩ := program_correct integerCellArguments a pc
  let c := {run integerCellArguments a with pc:=0}
  have src : c.indices 185211=momentCellSource a ∧ c.indices 185212=momentCellSource a+1 := by
    simp [c,integerCellArguments,momentCellSource,run,applyAssignment,destination,value,Nat.mul_comm]
  have dst : c.indices 185214=integerCellDestination a false ∧ c.indices 185215=integerCellDestination a true := by
    simp [c,integerCellArguments,integerCellDestination,run,applyAssignment,destination,value,Nat.mul_comm]
  have mem : c.memory=a.memory := run_memory _ _
  obtain ⟨copy,copyHalt⟩ := integer_cell_copy c rfl
  let f := relocateState (program integerCellArguments).length (afterIntegerCellCopy c)
  have separate : integerCellDestination a false≠integerCellDestination a true := by
    simp only [integerCellDestination,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
    omega
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ setup setupHalt copy,halted_sequence _ _ _ copyHalt,?_,?_,?_,?_⟩
  · intro imag
    cases imag <;> simp [f,relocateState,afterIntegerCellCopy,src.1,src.2,dst.1,dst.2,mem,separate,Ne.symm separate]
  · intro x h0 h1
    simp [f,relocateState,afterIntegerCellCopy,dst.1,dst.2,mem,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro k hk
    change (run integerCellArguments a).indices k=a.indices k
    apply run_index_outside
    intro instruction member equal
    have all : integerCellArguments.all (fun q=>decide (185210≤destination q ∧ destination q<185220))=true := by decide +kernel
    have bounds := of_decide_eq_true ((List.all_eq_true.mp all) instruction member)
    omega
  · intro k hk
    change (afterIntegerCellCopy c).registers k=a.registers k
    simp only [afterIntegerCellCopy,Function.update_of_ne (show k≠185220 by omega),
      Function.update_of_ne (show k≠185221 by omega)]
    exact congrFun (run_reals integerCellArguments a) k
end NLARootBatch.MomentConstruction
end

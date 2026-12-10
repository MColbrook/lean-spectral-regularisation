module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def resetTargetLoopArgs:List Assignment:=[.literal 190345 0,.literal 193233 1,.add 193227 190302 193233]
def unitTargetRadix:Program:=[.literal 190368 1 1,.halt]
def resetTargetLoop:=sequenceProgram (program resetTargetLoopArgs) unitTargetRadix
theorem reset_target_loop(a:MachineState)(pc:a.pc=0):
    ∃ f,execute resetTargetLoop 5 a=some f ∧ Halted resetTargetLoop f ∧
      f.indices 190345=0 ∧ f.indices 193227=a.indices 190302+1 ∧ f.registers 190368=1 ∧ f.memory=a.memory ∧
      (∀ j,j∉[190345,193233,193227] → f.indices j=a.indices j) ∧ ∀ j,j≠190368 → f.registers j=a.registers j:=by
  let b:=run resetTargetLoopArgs a
  let c:MachineState:={b with pc:=0}
  let f:MachineState:={c with pc:=1,registers:=Function.update c.registers 190368 1}
  have head:=program_correct resetTargetLoopArgs a pc
  have op:execute unitTargetRadix 1 c=some f:=by simp [f,c,unitTargetRadix,step,execute]
  have halt:Halted unitTargetRadix f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ head.1 head.2.1 op,halted_sequence _ _ _ halt,?_,?_,?_,run_memory _ _,?_,?_⟩
  · change b.indices 190345=0;simp [b,resetTargetLoopArgs,run,applyAssignment,destination,value]
  · change b.indices 193227=_;simp [b,resetTargetLoopArgs,run,applyAssignment,destination,value]
  · change Function.update c.registers 190368 (1:ℝ) 190368=1;simp
  · intro j keep;simp at keep
    change b.indices j=_
    simp [b,resetTargetLoopArgs,run,applyAssignment,destination,value,Function.update_apply,keep.1,keep.2.1,keep.2.2]
  · intro j keep
    change Function.update c.registers 190368 1 j=_
    rw [Function.update_of_ne keep];exact congrFun (run_reals resetTargetLoopArgs a) j
end NLARootBatch.LocalTarget
end

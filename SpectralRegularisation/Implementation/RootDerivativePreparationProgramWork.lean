module

public import SpectralRegularisation.Implementation.RootLargePrecisionCallerWork
public import SpectralRegularisation.Implementation.RootRecursiveRealFrameWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! One fixed339-entry preparation for the actual recursive derivative call.
It caches the original parent inputs, executes the checked normalized high
derivative and precision code, materializes sixteen initialized natural words
and two real precision words, and sets the child degree/source/frontier/request.
The child call itself is a separate recursive-program obligation.
Attribution: checked NaturalIndexCode, NaturalStackFrames and the fixed
sequential compiler/ChainExecution from UniformMatrixScheduler are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativePreparationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

def childAssignments : List Assignment := [
  .add 0 15 33310,.add 4500 18 33310,.add 15 16 33310,
  .add 17 5 33310,.literal 33000 1]

def preparationSources : List Program := [
  program parentAssignments,NLARootLargePrecisionProgram.preparationProgram,
  program captureAssignments,NLANaturalStackFrames.pushProgram 16,
  savePrecisionProgram,program childAssignments]

def preparationSize : ℕ := 338

def preparationProgram : Program := chainCode preparationSources 0 preparationSize++[.halt]

theorem preparation_source_size : (preparationSources.map List.length).sum=338 := by
  simp [preparationSources,program_length,
    parentAssignments,captureAssignments,childAssignments,
    NLARootLargePrecisionProgram.preparationProgram_length,
    NLANaturalStackFrames.pushProgram_length,precisionProgram_lengths.1]

theorem preparation_size : preparationSize=338 := rfl

theorem preparation_length : preparationProgram.length=339 := by
  rw [preparationProgram,List.length_append,chainCode_length,preparation_source_size]
  rfl

theorem preparation_halted (s : MachineState) (hpc : s.pc=preparationSize) :
    Halted preparationProgram s := by
  have hAt:=instruction_at_prefix (chainCode preparationSources 0 preparationSize) [] .halt
  rw [chainCode_length,preparation_source_size] at hAt
  simpa only [Halted,preparationProgram,hpc,preparationSize] using hAt

theorem prepared_trace_executes (initial output : MachineState) (ticks : ℕ)
    (h : ChainExecution preparationSources initial ticks output) :
    execute preparationProgram ticks {initial with pc:=0}=some {output with pc:=preparationSize} := by
  have he:=chainExecution_compile h [] [.halt] preparationSize
  simpa [preparationProgram,preparationSources] using he

theorem parent_inputs_kept (s : MachineState) (i : ℕ) (hi : i < 33300) :
    (run parentAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [parentAssignments,destination]
  omega

theorem child_values (s : MachineState) (hZero : s.indices 33310=0) :
    (run childAssignments s).indices 0=s.indices 15 ∧
      (run childAssignments s).indices 4500=s.indices 18 ∧
      (run childAssignments s).indices 15=s.indices 16 ∧
      (run childAssignments s).indices 17=s.indices 5 ∧
      (run childAssignments s).indices 33000=1 ∧
      (run childAssignments s).indices 5=s.indices 5 := by
  simp [childAssignments,run,applyAssignment,value,destination,hZero]

theorem child_index_frame (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) :
    (run childAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [childAssignments,destination]
  omega

end NLARootDerivativePreparationProgram
end

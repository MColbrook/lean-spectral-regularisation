module

public import SpectralRegularisation.Implementation.RootRecursiveFrameDataWork
public import SpectralRegularisation.Implementation.RootPrecisionExecutionWork
public import SpectralRegularisation.Implementation.SmallAnnulusCountNormalizedCallerWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Fixed ordinary-input entry to the bounded-degree root split search.
The original degree, request, source, frontier and caller stack/phase are cached.
The checked precision program is run with d=0 and scale=m+3, then the actual
three-query small controller runs with B=b+20m+20. Two actual field copies
save eta and its auxiliary accuracy above the small controller's scratch.
Attribution: existing precision, count-normalized search and ChainExecution
proofs are reused. This code produces split geometry, not recovered roots. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSmallPreparationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

def precisionAssignments : List Assignment := [
  .add 4400 33300 33310,.literal 4404 0,.literal 4406 3,
  .add 4405 4400 4406,.add 4500 33301 33310]

def savePrecisionProgram : Program := [.copy 6000 250 1,.copy 6001 251 2,.halt]

def savedPrecision (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 6000 (s.registers 250)) 6001 (s.registers 251)}

def searchAssignments : List Assignment := [
  .add 0 33300 33310,.add 15 33302 33310,.add 17 33303 33310,
  .add 33309 197 33310,.add 30000 33300 33310,.add 30001 33302 33310,
  .add 30002 33303 33310,.add 30003 197 33310]

def preparationSources (radix : ℕ) : List Program := [
  program parentAssignments,program precisionAssignments,NLARootPrecisionProgram.precisionProgram,
  savePrecisionProgram,program searchAssignments,NLASmallAnnulusCountNormalizedProgram.smallProgram radix]

def preparationSize (radix : ℕ) : ℕ :=
  (NLASmallAnnulusCountNormalizedProgram.smallProgram radix).length+86

def preparationProgram (radix : ℕ) : Program :=
  chainCode (preparationSources radix) 0 (preparationSize radix)++[.halt]

theorem preparation_source_size (radix : ℕ) :
    ((preparationSources radix).map List.length).sum=preparationSize radix := by
  simp [preparationSources,preparationSize,program_length,parentAssignments,precisionAssignments,
    searchAssignments,savePrecisionProgram,NLARootPrecisionProgram.precisionProgram_size]
  omega

theorem preparation_length (radix : ℕ) :
    (preparationProgram radix).length=(NLASmallAnnulusCountNormalizedProgram.smallProgram radix).length+87 := by
  rw [preparationProgram,List.length_append,chainCode_length,preparation_source_size]
  simp [preparationSize]

theorem preparation_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=preparationSize radix) :
    Halted (preparationProgram radix) s := by
  have hAt:=instruction_at_prefix (chainCode (preparationSources radix) 0 (preparationSize radix)) [] .halt
  rw [chainCode_length,preparation_source_size] at hAt
  simpa only [Halted,preparationProgram,hpc] using hAt

theorem preparation_trace_executes (radix : ℕ) (initial output : MachineState) (ticks : ℕ)
    (h : ChainExecution (preparationSources radix) initial ticks output) :
    execute (preparationProgram radix) ticks {initial with pc:=0}=
      some {output with pc:=preparationSize radix} := by
  have he:=chainExecution_compile h [] [.halt] (preparationSize radix)
  simpa [preparationProgram,preparationSources] using he

theorem precision_values (m b source arena top phase : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) :
    (run precisionAssignments s).indices 4400=m ∧ (run precisionAssignments s).indices 4404=0 ∧
      (run precisionAssignments s).indices 4405=m+3 ∧ (run precisionAssignments s).indices 4500=b := by
  rcases h with ⟨hM,hB,_,_,_,_,hZ⟩
  simp [precisionAssignments,run,applyAssignment,value,destination,hM,hB,hZ]

theorem search_values (m b source arena top phase B : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) (hB : s.indices 197=B) :
    (run searchAssignments s).indices 0=m ∧ (run searchAssignments s).indices 15=source ∧
      (run searchAssignments s).indices 17=arena ∧ (run searchAssignments s).indices 197=B ∧
      (run searchAssignments s).indices 33309=B ∧ (run searchAssignments s).indices 30000=m ∧
      (run searchAssignments s).indices 30001=source ∧ (run searchAssignments s).indices 30002=arena ∧
      (run searchAssignments s).indices 30003=B := by
  rcases h with ⟨hM,_,hS,hA,_,_,hZ⟩
  simp [searchAssignments,run,applyAssignment,value,destination,hM,hS,hA,hZ,hB]

theorem assignment_index_frame (args : List Assignment)
    (hArgs : args=precisionAssignments ∨ args=searchAssignments) (s : MachineState)
    (i : ℕ) (hi : 40000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [precisionAssignments,searchAssignments,destination] <;> omega

theorem assignment_cache_frame (args : List Assignment)
    (hArgs : args=precisionAssignments ∨ args=searchAssignments) (s : MachineState)
    (i : ℕ) (hi : i ∈ [33300,33301,33302,33303,33304,33305,33310]) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hArgs with rfl|rfl <;> simp [precisionAssignments,searchAssignments,destination] <;> omega

theorem savePrecision_execute (s : MachineState) (hpc : s.pc=0) :
    execute savePrecisionProgram 2 s=some (savedPrecision s) ∧ Halted savePrecisionProgram (savedPrecision s) := by
  constructor
  · simp [execute,step,savePrecisionProgram,hpc,savedPrecision]
  · rfl

theorem savePrecision_fields (s : MachineState) :
    (savedPrecision s).registers 6000=s.registers 250 ∧
      (savedPrecision s).registers 6001=s.registers 251 ∧
      (savedPrecision s).memory=s.memory ∧ (savedPrecision s).indices=s.indices ∧
      (∀ i,6200 ≤ i → (savedPrecision s).registers i=s.registers i) := by
  simp [savedPrecision,Function.update_of_ne]
  intro i hi
  simp [Function.update_of_ne (by omega : i≠6000),Function.update_of_ne (by omega : i≠6001)]

end NLARootSmallPreparationProgram
end

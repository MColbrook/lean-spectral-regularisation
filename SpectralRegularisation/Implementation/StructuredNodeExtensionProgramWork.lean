module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork
public import SpectralRegularisation.Implementation.StructuredFreshNodesLoopWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredNodeExtensionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Runtime metadata6200=n,6201=N,6202=old-node pointer,6203=new-node pointer. -/
structure Inputs (n N source destination : ℕ) (s : MachineState) : Prop where
  old_count : s.indices 6200=n
  new_count : s.indices 6201=N
  source_eq : s.indices 6202=source
  destination_eq : s.indices 6203=destination

def copyArguments : List Assignment :=
  [.literal 7 0,.literal 4 2,.mul 0 6200 4,.add 15 6202 7,.add 16 6203 7]

def tailArguments : List Assignment :=
  [.literal 7 0,.literal 4 2,.mul 6 6200 4,.add 17 6203 6,.add 14 6200 7,.sub 0 6201 6200]

def sources : List Program :=
  [program copyArguments,copyWordsProgram,program tailArguments,NLAStructuredFreshNodes.tailProgram]

def extensionProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

theorem extensionProgram_length : extensionProgram.length=40 := by
  simp [extensionProgram,chainCode_length,programSize,sources,program_length,copyArguments,
    tailArguments,copyWordsProgram,NLAStructuredFreshNodes.tailProgram]

theorem copy_arguments (n N source destination : ℕ) (s : MachineState) (h : Inputs n N source destination s) :
    let t := run copyArguments {s with pc:=0}
    t.indices 0=2*n ∧ t.indices 15=source ∧ t.indices 16=destination ∧
      (∀ i, 18 ≤ i → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count];ring
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.source_eq]
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.destination_eq]
  · intro i hi
    apply run_index_outside
    simp [copyArguments,NLANaturalIndexCode.destination]
    omega

theorem tail_arguments (n N source destination : ℕ) (s : MachineState) (h : Inputs n N source destination s) :
    let t := run tailArguments {s with pc:=0}
    t.indices 0=N-n ∧ t.indices 14=n ∧ t.indices 17=destination+2*n ∧
      (∀ i, 18 ≤ i → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [tailArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count,h.new_count]
  · simp [tailArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count]
  · simp [tailArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count,h.destination_eq];ring
  · intro i hi
    apply run_index_outside
    simp [tailArguments,NLANaturalIndexCode.destination]
    omega

theorem Inputs.transfer (n N source destination : ℕ) {s t : MachineState}
    (h : Inputs n N source destination s) (hi : ∀ i, 18 ≤ i → t.indices i=s.indices i) :
    Inputs n N source destination t :=
  ⟨(hi 6200 (by decide)).trans h.old_count,(hi 6201 (by decide)).trans h.new_count,
    (hi 6202 (by decide)).trans h.source_eq,(hi 6203 (by decide)).trans h.destination_eq⟩

theorem copy_real_writes : NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 9 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination copyWordsProgram
  decide

end NLAStructuredNodeExtensionProgram


module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.MemoryZeroWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredWordPaddingProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Counts are REAL word counts in ordinary Nat metadata, not array or
allocation instructions:6400=oldCount,6401=newCount,6402=source,6403=output. -/
structure Inputs (oldCount newCount source output : ℕ) (s : MachineState) : Prop where
  old_count : s.indices 6400=oldCount
  new_count : s.indices 6401=newCount
  source_eq : s.indices 6402=source
  output_eq : s.indices 6403=output

def copyArguments : List Assignment :=
  [.literal 7 0,.add 0 6400 7,.add 15 6402 7,.add 16 6403 7]

def zeroArguments : List Assignment :=
  [.literal 7 0,.sub 0 6401 6400,.add 16 6403 6400]

def sources : List Program :=
  [program copyArguments,copyWordsProgram,program zeroArguments,NLAMemoryZero.zeroProgram]

def padProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

theorem padProgram_length : padProgram.length=31 := by
  simp [padProgram,chainCode_length,programSize,sources,program_length,copyArguments,
    zeroArguments,copyWordsProgram,NLAMemoryZero.zeroProgram]

theorem copy_arguments (n N source output : ℕ) (s : MachineState) (h : Inputs n N source output s) :
    let t := run copyArguments {s with pc:=0}
    t.indices 0=n ∧ t.indices 15=source ∧ t.indices 16=output ∧
      (∀ i, 18 ≤ i → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count]
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.source_eq]
  · simp [copyArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.output_eq]
  · intro i hi
    apply run_index_outside
    simp [copyArguments,NLANaturalIndexCode.destination]
    omega

theorem zero_arguments (n N source output : ℕ) (s : MachineState) (h : Inputs n N source output s) :
    let t := run zeroArguments {s with pc:=0}
    t.indices 0=N-n ∧ t.indices 16=output+n ∧
      (∀ i, 18 ≤ i → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_⟩
  · simp [zeroArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count,h.new_count]
  · simp [zeroArguments,run,applyAssignment,value,NLANaturalIndexCode.destination,h.old_count,h.output_eq]
  · intro i hi
    apply run_index_outside
    simp [zeroArguments,NLANaturalIndexCode.destination]
    omega

theorem Inputs.transfer (n N source output : ℕ) {s t : MachineState}
    (h : Inputs n N source output s) (hi : ∀ i, 18 ≤ i → t.indices i=s.indices i) :
    Inputs n N source output t :=
  ⟨(hi 6400 (by decide)).trans h.old_count,(hi 6401 (by decide)).trans h.new_count,
    (hi 6402 (by decide)).trans h.source_eq,(hi 6403 (by decide)).trans h.output_eq⟩

theorem copy_real_writes : NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 9 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination copyWordsProgram
  decide

end NLAStructuredWordPaddingProgram


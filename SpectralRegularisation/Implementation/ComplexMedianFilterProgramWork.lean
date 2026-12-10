module

public import SpectralRegularisation.Implementation.ComplexMedianRootWork
public import SpectralRegularisation.Implementation.ComplexDiskFilterReadbackWork

@[expose] public section

/-! A separately versioned fixed program. The checked median and normalized
filter sources stay unchanged. Their halts overlap at the filter entry, so
all setup and filtering instructions are charged by the two original traces. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLAComplexMedianFilterProgram
open DeterministicSpectralRegularisation NLAComplexMedianProgram
  NLAComplexDiskFilterNormalized

def filterTail : Program := normalizedProgram.drop 1 |>.map (relocateInstruction 152 .halt)

def medianFilterProgram : Program :=
  embedProgram [] medianProgram filterTail (.indexLiteral 1 0 153)

theorem medianFilterProgram_length : medianFilterProgram.length=182 := rfl

theorem filter_embedding : medianFilterProgram=
    embedProgram (medianProgram.take 152) normalizedProgram [] .halt := by
  decide

theorem medianFilter_halted (s : MachineState) (hpc : s.pc=181) :
    Halted medianFilterProgram s := by
  have h : medianFilterProgram[181]?=some .halt := rfl
  simp [Halted,hpc,h]

theorem medianFilter_index_writes : programIndexWritesBelow medianFilterProgram 5111 := by
  unfold programIndexWritesBelow
  decide

theorem medianFilter_real_writes :
    NLARealRegisterFrames.programRealWritesBelow medianFilterProgram 10 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

end NLAComplexMedianFilterProgram
end

module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootDyadicNormRootWork
public import SpectralRegularisation.Implementation.RootComputedNewtonPhasesWork

@[expose] public section

/-! Compose the actual positive-scalar calibration, guarded reciprocal and
self-counted Newton program. The output scalar is an approximate reciprocal
square root. This module gives only literal program phases. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

def refinementAfter : Program :=
  [.literal 3 1 17,.div 1 3 1 18] ++
    computedNewtonProgram.map (relocateInstruction 18 .halt)

def refinementProgram : Program :=
  embedProgram [] NLARootDyadicNormEstimate.normProgram refinementAfter (.copy 0 0 16)

def refinementBefore : Program :=
  NLARootDyadicNormEstimate.normProgram.map (relocateInstruction 0 (.copy 0 0 16)) ++
    [.literal 3 1 17,.div 1 3 1 18]

def reciprocalReady (s : MachineState) : MachineState :=
  {s with
    pc := 18
    registers := Function.update (Function.update s.registers 3 1) 1 (s.registers 1)⁻¹}

theorem refinementProgram_length : refinementProgram.length=43 := rfl

theorem refinementBefore_length : refinementBefore.length=18 := rfl

theorem refinementProgram_as_newton :
    refinementProgram=embedProgram refinementBefore computedNewtonProgram [] .halt := by
  rfl

theorem refinement_return (s : MachineState) (hp : s.pc=15) :
    execute refinementProgram 1 s=some {s with pc:=16} := by
  simp [execute,step,refinementProgram,embedProgram,
    NLARootDyadicNormEstimate.normProgram,refinementAfter,hp,relocateInstruction]

theorem refinement_reciprocal (s : MachineState) (hp : s.pc=16)
    (hne : s.registers 1≠0) :
    execute refinementProgram 2 s=some (reciprocalReady s) := by
  simp [execute,step,refinementProgram,embedProgram,
    NLARootDyadicNormEstimate.normProgram,refinementAfter,hp,hne,reciprocalReady]

end NLARootReciprocalSqrt
end

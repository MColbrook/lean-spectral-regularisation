module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Only raw n0,A15,delta REAL89 are read. All work pointers are allocated by these instructions. -/
def allocatorAssignments : List Assignment := [
  .literal 65201 2,.mul 65200 0 0,.mul 65200 65201 65200,.mul 65202 65201 0,
  .add 16 15 65200,.add 17 16 65200,.add 18 17 65200,
  .add 19 18 65200,.add 20 19 65200,.add 21 20 65200,
  .add 22 21 65202,.add 23 22 65202,.add 24 23 65200]

def allocatorProgram : Program :=program allocatorAssignments

def sources (inverseProgram : Program) : List Program :=
  [allocatorProgram,NLARootSeedCharacteristicMachine.characteristicProgram inverseProgram]

def allocatedProgram (inverseProgram : Program) : Program :=stagesProgram (sources inverseProgram)

def matrixSpan (s : MachineState) : ℕ :=2*(s.indices 0*s.indices 0)
def vectorSpan (s : MachineState) : ℕ :=2*s.indices 0

end NLARootSeedAllocatedMachine
end

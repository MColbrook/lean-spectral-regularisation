module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootSeedStageCompositionWork
public import SpectralRegularisation.Implementation.RootSeedProductBudgetWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def targetQ (n : ℕ) : ℕ := 200*((n*n)*(n*n))

def setupAssignments : List Assignment := [
  .mul 105 0 0,.mul 105 105 105,.literal 106 200,.mul 105 106 105,.literal 107 0]

def saveAssignments : List Assignment := [.add 18 100 107]

def setupProgram : Program := program setupAssignments
def saveProgram : Program := program saveAssignments

def sources : List Program := [setupProgram,NLANaturalCeilLog.ceilLogProgram,saveProgram]
def precisionProgram : Program := stagesProgram sources

end NLARootSeedPrecisionMachine
end

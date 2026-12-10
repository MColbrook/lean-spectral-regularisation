module

public import SpectralRegularisation.Implementation.FastWeightedPhaseAnalyticWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastComputedPhaseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 40511 128,.mul 40512 17 40511,.add 40515 40300 40512,
  .literal 40513 1000,.mul 40514 40500 40515,.mul 40518 40513 40514,
  .add 40519 17 40510,.add 40403 40500 40500]

def budgetStop : Instruction := .indexLiteral 40510 0 15

def budgetPrefix : Program := NLADyadicWeightBudget.budgetProgram.map (relocateInstruction 0 budgetStop)

def setupStop : Instruction := .indexToReal 44 40518 24

def setupBlock : Program := (program setupAssignments).map (relocateInstruction 15 setupStop)

def beforePhase : Program := budgetPrefix++setupBlock

def phaseTail (k : ℕ) : Program :=
  (NLAFastWeightedPhaseProgram.phaseProgram k).map (relocateInstruction 24 .halt)

def computedProgram (k : ℕ) : Program :=
  embedProgram beforePhase (NLAFastWeightedPhaseProgram.phaseProgram k) [] .halt

def degreeBudget (K A : ℕ) : ℕ := K+128*A

theorem budgetPrefix_length : budgetPrefix.length=15 := by
  simp [budgetPrefix,NLADyadicWeightBudget.budgetProgram_length]

theorem beforePhase_length : beforePhase.length=24 := by
  simp [beforePhase,budgetPrefix_length,setupBlock,program_length,setupAssignments]

theorem program_length (k : ℕ) : (computedProgram k).length=
    (NLAFastWeightedPhaseProgram.phaseProgram k).length+24 := by
  simp [computedProgram,embedProgram,beforePhase_length,Nat.add_comm]

theorem as_budget_embed (k : ℕ) : computedProgram k=
    embedProgram [] NLADyadicWeightBudget.budgetProgram (setupBlock++phaseTail k) budgetStop := by
  simp [computedProgram,embedProgram,beforePhase,budgetPrefix,phaseTail,setupBlock,
    NLADyadicWeightBudget.budgetProgram_length,NLANaturalIndexCode.program_length,setupAssignments,List.append_assoc]

theorem as_setup_embed (k : ℕ) : computedProgram k=
    embedProgram budgetPrefix (program setupAssignments) (phaseTail k) setupStop := by
  simp [computedProgram,embedProgram,beforePhase,setupBlock,phaseTail,budgetPrefix_length,
    NLANaturalIndexCode.program_length,setupAssignments,List.append_assoc]

end NLAFastComputedPhaseProgram

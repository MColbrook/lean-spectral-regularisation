module

public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateDataWork

@[expose] public section

/-! Put the normalized rank-one source and the fresh matched queries
in the general adoption kernel's calling convention. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open DeterministicSpectralRegularisation NLANaturalIndexCode

def candidateSet : List Assignment := [
  .literal 128339 0,.literal 1 1,.literal 2 1,.add 15 120004 128339,
  .add 16 128311 128339,.add 17 128314 128339,.add 18 128312 128339,
  .add 19 96081 128339,.add 20 120002 128339,.add 21 120003 128339]

def candidateReady (s : MachineState) :=run candidateSet {s with pc:=0}

theorem candidate_inputs (s : MachineState) :
    NLALocalIterationCandidateData.Inputs (s.indices 0) 1 1 (s.indices 120004) (s.indices 128311)
      (s.indices 128314) (s.indices 128312) (s.indices 96081) (s.indices 120002) (s.indices 120003)
      (s.indices 31) (candidateReady s) := by
  constructor <;> simp [candidateReady,candidateSet,run,applyAssignment,destination,value,Function.update]

theorem candidate_exec (s : MachineState) :
    execute (program candidateSet) 10 {s with pc:=0}=some (candidateReady s) ∧
      Halted (program candidateSet) (candidateReady s) ∧ (candidateReady s).memory=s.memory := by
  have h:=program_correct candidateSet {s with pc:=0} rfl
  exact ⟨h.1,h.2.1,run_memory _ _⟩

end NLARootIndividualCoordinateCall
end

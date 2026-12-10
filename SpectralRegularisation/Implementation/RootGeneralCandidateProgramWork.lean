module

public import SpectralRegularisation.Implementation.RootGeneralCandidateScaleAssignmentsWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateNormBoundaryWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One finite charged program invokes the raw paired-cofactor builder, the
positive column normalization, five index assignments and the rectangular
division. The two ranks and all array addresses are runtime inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLALocalIterationCandidateProgram.candidateProgram scheme,NLARootCandidateNormalizationCaller.program,
    NLANaturalIndexCode.program scaleAssignments,NLARootStoredColumnDivision.program]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ := ((sources scheme).map List.length).sum

def program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (a : MachineState)
    (hp : a.pc=size scheme) : Halted (program scheme) a := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

end NLARootGeneralCandidate
end

module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontRangesWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfApplyExecutionWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfProgressWork

@[expose] public section

/-! Fixed ordinary-input half round of the outer full-GCD controller:
compute the HGCD transform, apply it, and discover both resulting degrees. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfRoundProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)

def sourceAssignments : List Assignment := [
  .literal 12020 0,.add 12000 2002 12020,.add 12001 2003 12020]

def halfRoundProgram (power : ℕ) : Program := sequence (program sourceAssignments)
  (sequence (NLAPolynomialHalfGcdRawFrontProgram.frontendProgram (2^power))
    (NLAPolynomialFullGcdApplyProgram.applyProgram (2^power)))

theorem source_values (s : MachineState) :
    (run sourceAssignments s).indices 12000=s.indices 2002 ∧
      (run sourceAssignments s).indices 12001=s.indices 2003 ∧
      (run sourceAssignments s).indices 12020=0 := by
  simp [sourceAssignments,run,applyAssignment,value,destination]

theorem source_index (s : MachineState) (i : ℕ)
    (h0 : i≠12000) (h1 : i≠12001) (hz : i≠12020) :
    (run sourceAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [sourceAssignments,destination]
  omega

theorem halfRoundProgram_length (power : ℕ) : (halfRoundProgram power).length=
    (NLAPolynomialHalfGcdRawFrontProgram.frontendProgram (2^power)).length+
      (NLAPolynomialFullGcdApplyProgram.applyProgram (2^power)).length+4 := by
  simp [halfRoundProgram,NLAPolynomialFirstReturn.sequence_length,program_length,sourceAssignments]
  omega

end NLAPolynomialFullGcdHalfRoundProgram
end

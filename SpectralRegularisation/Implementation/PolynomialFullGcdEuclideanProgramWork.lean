module

public import SpectralRegularisation.Implementation.PolynomialEuclideanDivisionWork
public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork

@[expose] public section

/-! The actual Euclidean continuation after one computed half-round.
It publishes (D,C % D), the computed quotient, and the unchanged half-transform
pointer. It does not yet accumulate the full outer transform or weight. -/
noncomputable section
namespace NLAPolynomialFullGcdEuclideanProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)

def inputAssignments : List Assignment := [
  .literal 13010 0,.add 13000 0 13010,.add 13001 1 13010,
  .add 13002 15 13010,.add 13003 16 13010,.add 13004 18 13010,
  .add 13005 19 13010,.add 1513 0 13010,.add 1514 1 13010,
  .add 1517 15 13010,.add 1518 16 13010,.add 1601 17 13010,.literal 1600 0]

def outputAssignments : List Assignment := [
  .add 0 13001 13010,.add 1 13000 13010,.add 15 13003 13010,
  .add 16 1526 13010,.add 17 1601 13010,.add 18 1524 13010,
  .add 19 1525 13010,.add 20 13004 13010,.add 21 13005 13010]

def continuationProgram (k : ℕ) : Program := sequence (program inputAssignments)
  (sequence (NLAPolynomialEuclideanDivision.euclideanProgram k) (program outputAssignments))

theorem input_values (s : MachineState) :
    let v := run inputAssignments s
    v.indices 13010=0 ∧ v.indices 13000=s.indices 0 ∧ v.indices 13001=s.indices 1 ∧
    v.indices 13002=s.indices 15 ∧ v.indices 13003=s.indices 16 ∧
    v.indices 13004=s.indices 18 ∧ v.indices 13005=s.indices 19 ∧
    v.indices 1513=s.indices 0 ∧ v.indices 1514=s.indices 1 ∧
    v.indices 1517=s.indices 15 ∧ v.indices 1518=s.indices 16 ∧
    v.indices 1601=s.indices 17 ∧ v.indices 1600=0 := by
  simp [inputAssignments,run,applyAssignment,value,destination]

theorem output_values (s : MachineState) (hz : s.indices 13010=0) :
    let v := run outputAssignments s
    v.indices 0=s.indices 13001 ∧ v.indices 1=s.indices 13000 ∧
    v.indices 15=s.indices 13003 ∧ v.indices 16=s.indices 1526 ∧
    v.indices 17=s.indices 1601 ∧ v.indices 18=s.indices 1524 ∧
    v.indices 19=s.indices 1525 ∧ v.indices 20=s.indices 13004 ∧
    v.indices 21=s.indices 13005 := by
  simp [outputAssignments,run,applyAssignment,value,destination,hz]

theorem input_frame (s : MachineState) (i : ℕ) (hi : 13020 ≤ i) :
    (run inputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [inputAssignments,destination]
  omega

theorem output_frame (s : MachineState) (i : ℕ) (hi : 22 ≤ i) :
    (run outputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [outputAssignments,destination]
  omega

theorem continuationProgram_length (k : ℕ) : (continuationProgram k).length =
    (NLAPolynomialEuclideanDivision.euclideanProgram k).length+24 := by
  simp [continuationProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
    inputAssignments,outputAssignments]
  omega

end NLAPolynomialFullGcdEuclideanProgram
end

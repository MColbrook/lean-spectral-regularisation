module

public import SpectralRegularisation.Implementation.PolynomialEuclideanMatrixWork

@[expose] public section

/-! Actual E(q) times the half-round transform, preserving the next pair.
The output crop capacity is caller-supplied; algebra must justify its support. -/
noncomputable section
namespace NLAPolynomialFullGcdMatrixUpdateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)

def inputAssignments : List Assignment := [
  .literal 14010 0,.add 14001 0 14010,.add 14002 1 14010,
  .add 14003 15 14010,.add 14004 16 14010,.add 1500 14000 14010,
  .add 1608 20 14010,.add 1609 21 14010,.add 1524 18 14010,
  .add 1525 19 14010,.add 1601 17 14010,.literal 1600 0]

def outputAssignments : List Assignment := [
  .add 0 14001 14010,.add 1 14002 14010,.add 15 14003 14010,
  .add 16 14004 14010,.add 17 1601 14010,.add 18 1522 14010,.add 19 1523 14010]

def updateProgram (k : ℕ) : Program := sequence (program inputAssignments)
  (sequence (NLAPolynomialEuclideanMatrix.matrixProgram k) (program outputAssignments))

theorem input_values (s : MachineState) :
    let v:=run inputAssignments s
    v.indices 14010=0 ∧ v.indices 14001=s.indices 0 ∧ v.indices 14002=s.indices 1 ∧
    v.indices 14003=s.indices 15 ∧ v.indices 14004=s.indices 16 ∧
    v.indices 1500=s.indices 14000 ∧ v.indices 1608=s.indices 20 ∧
    v.indices 1609=s.indices 21 ∧ v.indices 1524=s.indices 18 ∧
    v.indices 1525=s.indices 19 ∧ v.indices 1601=s.indices 17 ∧ v.indices 1600=0 := by
  simp [inputAssignments,run,applyAssignment,value,destination]

theorem output_values (s : MachineState) (hz : s.indices 14010=0) :
    let v:=run outputAssignments s
    v.indices 0=s.indices 14001 ∧ v.indices 1=s.indices 14002 ∧
    v.indices 15=s.indices 14003 ∧ v.indices 16=s.indices 14004 ∧
    v.indices 17=s.indices 1601 ∧ v.indices 18=s.indices 1522 ∧ v.indices 19=s.indices 1523 := by
  simp [outputAssignments,run,applyAssignment,value,destination,hz]

theorem input_frame (s : MachineState) (i : ℕ) (hi : 14020 ≤ i) :
    (run inputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [inputAssignments,destination]
  omega

theorem output_frame (s : MachineState) (i : ℕ) (hi : 20 ≤ i) :
    (run outputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [outputAssignments,destination]
  omega

theorem updateProgram_length (k : ℕ) : (updateProgram k).length =
    (NLAPolynomialEuclideanMatrix.matrixProgram k).length+21 := by
  simp [updateProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
    inputAssignments,outputAssignments]
  omega

end NLAPolynomialFullGcdMatrixUpdateProgram
end

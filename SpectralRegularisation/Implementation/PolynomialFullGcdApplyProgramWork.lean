module

public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeStartWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdStepWork

@[expose] public section

/-! Fixed outer-round matrix application and actual degree discovery.
The six table padding and concrete Toom matrix application are reused.
Whole semantics and costs are separate from the code/value lemmas here. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdApplyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)

def inputAssignments : List Assignment := [
  .literal 12010 0,.add 12012 15 12010,.add 12013 0 12010,
  .add 12014 18 12010,.add 12015 19 12010,
  .add 1500 18 12010,.add 1501 19 12010,.add 1608 15 12010,
  .add 1609 0 12010,.add 1502 12000 12010,.add 1503 12001 12010,
  .add 1601 17 12010,.literal 1600 0]

def scanAssignments : List Assignment := [
  .literal 12010 0,.add 1500 1519 12010,.add 1501 1519 12010,
  .add 1502 1517 12010,.add 1503 1518 12010,.literal 1600 0]

def outputAssignments : List Assignment := [
  .add 0 1500 12010,.add 1 1501 12010,.add 15 1502 12010,
  .add 16 1503 12010,.add 17 1601 12010,.add 18 12012 12010,.add 19 12013 12010]

def prefixProgram (radix : ℕ) : Program :=
  sequence (program inputAssignments) (NLAPolynomialFirstReturn.paddedProgram radix)

def tailProgram : Program := sequence (program scanAssignments)
  (sequence NLAPolynomialHalfGcdNodeStart.startProgram (program outputAssignments))

def applyProgram (radix : ℕ) : Program := sequence (prefixProgram radix) tailProgram

theorem input_values (s : MachineState) :
    let v:=run inputAssignments s
    v.indices 12010=0 ∧ v.indices 12012=s.indices 15 ∧ v.indices 12013=s.indices 0 ∧
    v.indices 12014=s.indices 18 ∧ v.indices 12015=s.indices 19 ∧
    v.indices 1500=s.indices 18 ∧ v.indices 1501=s.indices 19 ∧
    v.indices 1608=s.indices 15 ∧ v.indices 1609=s.indices 0 ∧
    v.indices 1502=s.indices 12000 ∧ v.indices 1503=s.indices 12001 ∧
    v.indices 1601=s.indices 17 ∧ v.indices 1600=0 := by
  simp [inputAssignments,run,applyAssignment,value,destination]

theorem scan_values (s : MachineState) :
    let v:=run scanAssignments s
    v.indices 12010=0 ∧ v.indices 1500=s.indices 1519 ∧ v.indices 1501=s.indices 1519 ∧
    v.indices 1502=s.indices 1517 ∧ v.indices 1503=s.indices 1518 ∧ v.indices 1600=0 := by
  simp [scanAssignments,run,applyAssignment,value,destination]

theorem output_values (s : MachineState) (hz:s.indices 12010=0) :
    let v:=run outputAssignments s
    v.indices 0=s.indices 1500 ∧ v.indices 1=s.indices 1501 ∧
    v.indices 15=s.indices 1502 ∧ v.indices 16=s.indices 1503 ∧
    v.indices 17=s.indices 1601 ∧ v.indices 18=s.indices 12012 ∧ v.indices 19=s.indices 12013 := by
  simp [outputAssignments,run,applyAssignment,value,destination,hz]

theorem input_frame (s : MachineState) (i : ℕ) (hi : 12020 ≤ i) :
    (run inputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [inputAssignments,destination]
  omega

theorem scan_frame (s : MachineState) (i : ℕ) (hi : 1531 ≤ i) (h0 : i ≠ 1600) (hz : i ≠ 12010) :
    (run scanAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [scanAssignments,destination]
  omega

theorem output_frame (s : MachineState) (i : ℕ) (hi : 20 ≤ i) :
    (run outputAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [outputAssignments,destination]
  omega

theorem applyProgram_length (radix : ℕ) : (applyProgram radix).length =
    (NLAPolynomialFirstReturn.paddedProgram radix).length+134 := by
  simp [applyProgram,prefixProgram,tailProgram,NLAPolynomialFirstReturn.sequence_length,program_length,inputAssignments,
    scanAssignments,outputAssignments,NLAPolynomialHalfGcdNodeStart.startProgram_length]
  omega

end NLAPolynomialFullGcdApplyProgram
end

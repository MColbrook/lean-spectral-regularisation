module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultExecutionWork

@[expose] public section

/-! Charged copy of the computed gcd representative and its two actual Bezout
rows to a fresh common-capacity buffer. This avoids in-place writes to any
possible original-input representative returned by the raw algorithm. -/
noncomputable section
namespace NLAPolynomialFullGcdResultCopyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn

def setupAssignments : List Assignment := [
 .literal 16010 0,.literal 16011 2,
 .add 16000 0 16010,.add 16001 15 16010,.add 16002 16 16010,
 .add 16003 17 16010,.add 16004 18 16010,
 .add 1420 17 16010,.add 1421 18 16010,
 .add 1400 15 16010,.add 1401 0 16010,
 .add 1402 16 16010,.add 1403 17 16010,
 .mul 16012 17 16011,.add 1404 16 16012,.add 1405 17 16010]

def returnAssignments : List Assignment := [
 .add 0 16000 16010,.add 15 16004 16010,
 .mul 16012 16003 16011,.add 16 16004 16012,.add 17 16003 16010,
 .literal 16013 6,.mul 16013 16003 16013,.add 18 16004 16013]

def copyResultProgram : Program := sequence (program setupAssignments)
  (sequence (NLAPolynomialTablePadMachine.tablesProgram 3) (program returnAssignments))

def inputPolynomial (c a b : Polynomial ℂ) : ℕ → Polynomial ℂ
 | 0 => c | 1 => a | _ => b

theorem setup_values (s : MachineState) :
 let v:=run setupAssignments s
 v.indices 16010=0 ∧ v.indices 16011=2 ∧ v.indices 16000=s.indices 0 ∧
 v.indices 16001=s.indices 15 ∧ v.indices 16002=s.indices 16 ∧
 v.indices 16003=s.indices 17 ∧ v.indices 16004=s.indices 18 ∧
 v.indices 1420=s.indices 17 ∧ v.indices 1421=s.indices 18 ∧
 v.indices 1400=s.indices 15 ∧ v.indices 1401=s.indices 0 ∧
 v.indices 1402=s.indices 16 ∧ v.indices 1403=s.indices 17 ∧
 v.indices 1404=s.indices 16+2*s.indices 17 ∧ v.indices 1405=s.indices 17 := by
 simp [setupAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem return_values (s : MachineState) (hz : s.indices 16010=0) (ht : s.indices 16011=2) :
 let v:=run returnAssignments s
 v.indices 0=s.indices 16000 ∧ v.indices 15=s.indices 16004 ∧
 v.indices 16=s.indices 16004+2*s.indices 16003 ∧ v.indices 17=s.indices 16003 ∧
 v.indices 18=s.indices 16004+6*s.indices 16003 := by
 simp [returnAssignments,run,applyAssignment,value,destination,hz,ht,Nat.mul_comm]

theorem assignments_frame (s : MachineState) (args : List Assignment)
 (h : args∈[setupAssignments,returnAssignments]) (i : ℕ) (hi : 16020 ≤ i) :
 (run args s).indices i=s.indices i := by
 apply run_index_outside
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl <;> simp [setupAssignments,returnAssignments,destination] <;> omega

end NLAPolynomialFullGcdResultCopyProgram
end

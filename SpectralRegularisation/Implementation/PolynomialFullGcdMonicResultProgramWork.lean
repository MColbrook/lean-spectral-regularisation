module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterReturnWork
public import SpectralRegularisation.Implementation.PolynomialNormalizationWork203502Dependency

@[expose] public section

/-! Linear charged frontend after the raw outer GCD. It normalizes the
computed first polynomial and divides the two stored Bezout rows by its
actual leading coefficient. All three arrays remain ordinary complex words. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicResultProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence)

def saveAssignments : List Assignment := [
 .literal 16010 0,.literal 16011 2,
 .add 16000 0 16010,.add 16001 15 16010,.add 16002 16 16010,
 .add 16003 17 16010,.add 16004 18 16010]

def rowAssignments (second : Bool) : List Assignment :=
 if second then [.mul 16012 16003 16011,.add 15 16002 16012,.add 16 16003 16010]
 else [.add 15 16002 16010,.add 16 16003 16010]

def returnAssignments : List Assignment := [
 .add 15 16001 16010,.add 16 16002 16010,.add 17 16003 16010,
 .add 18 16004 16010,.mul 19 16003 16011,.add 19 16002 19]

def prefixProgram : Program := sequence (program saveAssignments) NLAPolynomialNormalization.normalizationProgram

def rowProgram (second : Bool) : Program :=
 sequence (program (rowAssignments second)) NLAComplexPolynomialScale.scaleProgram

def normalizeResultProgram : Program := sequence prefixProgram
 (sequence (rowProgram false) (sequence (rowProgram true) (program returnAssignments)))

theorem normalizeResultProgram_length : normalizeResultProgram.length=121 := by
 simp [normalizeResultProgram,prefixProgram,rowProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
  saveAssignments,rowAssignments,returnAssignments,NLAPolynomialNormalization.normalizationProgram_length,
  NLAComplexPolynomialScale.scaleProgram_length]

theorem save_values (s : MachineState) :
 let v:=run saveAssignments s
 v.indices 16010=0 ∧ v.indices 16011=2 ∧ v.indices 16000=s.indices 0 ∧
 v.indices 16001=s.indices 15 ∧ v.indices 16002=s.indices 16 ∧
 v.indices 16003=s.indices 17 ∧ v.indices 16004=s.indices 18 ∧
 v.indices 0=s.indices 0 ∧ v.indices 15=s.indices 15 := by
 simp [saveAssignments,run,applyAssignment,value,destination]

theorem row_values (second : Bool) (s : MachineState) (hz : s.indices 16010=0)
    (ht : s.indices 16011=2) :
 (run (rowAssignments second) s).indices 15=s.indices 16002+(if second then 2*s.indices 16003 else 0) ∧
 (run (rowAssignments second) s).indices 16=s.indices 16003 := by
 cases second <;> simp [rowAssignments,run,applyAssignment,value,destination,hz,ht,Nat.mul_comm]

theorem return_values (s : MachineState) (hz : s.indices 16010=0) (ht : s.indices 16011=2) :
 let v:=run returnAssignments s
 v.indices 15=s.indices 16001 ∧ v.indices 16=s.indices 16002 ∧
 v.indices 17=s.indices 16003 ∧ v.indices 18=s.indices 16004 ∧
 v.indices 19=s.indices 16002+2*s.indices 16003 := by
 simp [returnAssignments,run,applyAssignment,value,destination,hz,ht,Nat.mul_comm]

theorem assignment_frame (s : MachineState) (a : List Assignment)
    (ha : a∈[saveAssignments,rowAssignments false,rowAssignments true,returnAssignments])
    (i : ℕ) (hi : 16020 ≤ i) : (run a s).indices i=s.indices i := by
 apply run_index_outside
 simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
 rcases ha with rfl|rfl|rfl|rfl <;>
  simp [saveAssignments,rowAssignments,returnAssignments,destination] <;> omega

end NLAPolynomialFullGcdMonicResultProgram
end

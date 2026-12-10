module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryInverseCropExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowExecutionWork

@[expose] public section

/-! The same fixed coefficient-bits pipeline, followed by charged actual
remainder/crop and the existing complete raw Laurent-row program. No array
of length2^K is constructed. Persistent S metadata uses32000/32002.
The raw-row routine already computes S', so it is not multiplied twice. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryLaurentProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryStageSequence

def cropAssignments : List Assignment := [
  .literal 32013 0,.add 32004 19 32013,.add 32005 17 32013,.add 32006 18 32013]

def cropEntry (radix : ℕ) : Program := sequenceProgram (program cropAssignments)
  (NLABalancedRecoveryInverseCropProgram.rootProgram radix)

def compactInverseProgram (radix power : ℕ) : Program :=
  sequenceProgram (NLABalancedRecoveryInverseProgram.inverseProgram radix power) (cropEntry radix)

def rowAssignments : List Assignment := [
  .literal 32013 0,.add 3000 32000 32013,.add 3001 16 32013,
  .add 3002 32002 32013,.add 3003 16 32013,.add 3004 17 32013]

def rowEntry (radix : ℕ) : Program := sequenceProgram (program rowAssignments)
  (NLABrentKungRawLaurentRowProgram.rawRowProgram radix)

def laurentProgram (radix power : ℕ) : Program :=
  sequenceProgram (compactInverseProgram radix power) (rowEntry radix)

theorem assignment_lengths : cropAssignments.length=4 ∧ rowAssignments.length=6 := by
  simp [cropAssignments,rowAssignments]

theorem crop_setup_values (s : MachineState) :
    let t:=run cropAssignments {s with pc:=0}
    t.indices 32004=s.indices 19 ∧ t.indices 32005=s.indices 17 ∧
      t.indices 32006=s.indices 18 ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32013,32004,32005,32006] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [cropAssignments,run,applyAssignment,destination,value])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [cropAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem row_setup_values (m source output frontier : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hSource : s.indices 32002=source)
    (hOutput : s.indices 16=output) (hFront : s.indices 17=frontier) :
    let t:=run rowAssignments {s with pc:=0}
    t.indices 3000=m ∧ t.indices 3001=output ∧ t.indices 3002=source ∧
      t.indices 3003=output ∧ t.indices 3004=frontier ∧ t.memory=s.memory ∧
      t.registers=s.registers ∧
      (∀ i,i∉[32013,3000,3001,3002,3003,3004] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [rowAssignments,run,applyAssignment,destination,value,hM,hSource,hOutput,hFront])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [rowAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination])

end NLABalancedRecoveryLaurentProgram
end

module

public import SpectralRegularisation.Implementation.PolynomialIntegrationProgramWork
public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Charged preparation, integration and sign for the recovery log tail.
Persistent input32009=k; ordinary input row at16 and fresh arena17.
Private Nat metadata32013..15,32020..23. No power-sum/log table is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryNegativeIntegralProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABalancedRecoveryStageSequence

def integrationAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .add 32020 16 32013,.add 32021 17 32013,
  .add 0 32009 32013,.add 15 16 32015,.add 16 17 32013]

def scaleAssignments : List Assignment := [.add 15 32021 32013,.add 16 0 32013]

def finishAssignments : List Assignment := [
  .add 32022 0 32013,.mul 32023 0 32015,.add 17 32021 32023,.add 16 32021 32013]

def negativeScalarProgram : Program := [.literal 8 (-1) 1,.literal 9 0 2,.halt]

def scalarState (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 8 (-1)) 9 0}

def integrationEntry : Program := sequenceProgram (program integrationAssignments)
  NLAPolynomialIntegrationMachine.integrationProgram

def signEntry : Program := sequenceProgram (program scaleAssignments)
  (sequenceProgram negativeScalarProgram NLAComplexPolynomialScale.scaleProgram)

def rootProgram : Program := sequenceProgram (sequenceProgram integrationEntry signEntry)
  (program finishAssignments)

theorem assignment_lengths : integrationAssignments.length=8 ∧ scaleAssignments.length=2 ∧
    finishAssignments.length=4 := by simp [integrationAssignments,scaleAssignments,finishAssignments]

theorem integration_setup_values (k source B : ℕ) (s : MachineState)
    (hk : s.indices 32009=k) (hS : s.indices 16=source) (hB : s.indices 17=B) :
    let t:=run integrationAssignments {s with pc:=0}
    t.indices 0=k ∧ t.indices 15=source+2 ∧ t.indices 16=B ∧
      t.indices 32013=0 ∧ t.indices 32014=1 ∧ t.indices 32015=2 ∧
      t.indices 32020=source ∧ t.indices 32021=B ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32013,32014,32015,32020,32021,0,15,16] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [integrationAssignments,run,applyAssignment,destination,value,hk,hS,hB])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [integrationAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem scale_setup_values (K B : ℕ) (s : MachineState)
    (hCount : s.indices 0=K) (hB : s.indices 32021=B) (hZero : s.indices 32013=0) :
    let t:=run scaleAssignments {s with pc:=0}
    t.indices 15=B ∧ t.indices 16=K ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[15,16] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [scaleAssignments,run,applyAssignment,destination,value,hCount,hB,hZero])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [scaleAssignments] at ha
     rcases ha with rfl|rfl <;> simp_all [destination])

theorem finish_setup_values (K B : ℕ) (s : MachineState)
    (hCount : s.indices 0=K) (hB : s.indices 32021=B) (hZero : s.indices 32013=0)
    (hTwo : s.indices 32015=2) :
    let t:=run finishAssignments {s with pc:=0}
    t.indices 0=K ∧ t.indices 16=B ∧ t.indices 17=B+2*K ∧
      t.indices 32022=K ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32022,32023,17,16] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [finishAssignments,run,applyAssignment,destination,value,hCount,hB,hZero,hTwo,Nat.mul_comm])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [finishAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem negativeScalarProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute negativeScalarProgram 2 s=some (scalarState s) ∧
      Halted negativeScalarProgram (scalarState s) ∧
      (scalarState s).memory=s.memory ∧ (scalarState s).indices=s.indices ∧
      NLAPolynomialDegree.leadingValue (scalarState s)=(-1:ℂ) ∧
      (∀ i,10 ≤ i → (scalarState s).registers i=s.registers i) := by
  refine ⟨?_,?_,rfl,rfl,?_,?_⟩
  · simp [execute,step,negativeScalarProgram,scalarState,hpc]
  · simp [Halted,negativeScalarProgram,scalarState]
  · apply Complex.ext <;> simp [NLAPolynomialDegree.leadingValue,scalarState]
  · intro i hi
    have hi8 : i≠8 := by omega
    have hi9 : i≠9 := by omega
    simp [scalarState,hi8,hi9]

theorem negative_scaled_polynomial (p : Polynomial ℂ) :
    NLAComplexPolynomialScale.scaledPolynomial p (-1)=-p := by
  simp [NLAComplexPolynomialScale.scaledPolynomial]

theorem read_tail (memory : ℕ→ℝ) (source i : ℕ) :
    NLAPolynomialDegree.readComplex memory (source+2) i=
      NLAPolynomialDegree.readComplex memory source (i+1) := by
  apply Complex.ext
  all_goals simp only [NLAPolynomialDegree.readComplex]
  all_goals congr 1 <;> omega

end NLABalancedRecoveryNegativeIntegralProgram
end

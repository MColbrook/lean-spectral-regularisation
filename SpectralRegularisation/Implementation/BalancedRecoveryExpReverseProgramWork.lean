module

public import SpectralRegularisation.Implementation.PolynomialExpExecutionWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Fixed concrete finite-exp and padded reversal from ordinary log words.
Input32009=k,16=logbase. Output reuses logbase; intermediate output and
computed exp workspace are fresh after4(k+1) words. No exp/result table input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryExpReverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABalancedRecoveryStageSequence

def expAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .add 32022 32009 32014,.add 32024 16 32013,
  .mul 32023 32022 32015,.add 32025 32024 32023,.add 32026 32025 32023,
  .add 0 32022 32013,.add 1 32022 32013,.add 15 32024 32013,
  .add 16 32025 32013,.add 17 32026 32013]

def reverseAssignments : List Assignment := [
  .add 32027 5018 32013,.add 0 32022 32013,.add 15 32025 32013,.add 16 32024 32013]

def finishAssignments : List Assignment := [
  .add 0 32022 32013,.add 16 32024 32013,.add 17 32027 32013]

def expEntry (radix : ℕ) : Program := sequenceProgram (program expAssignments)
  (NLAPolynomialExpProgram.rootProgram radix)

def reverseEntry : Program := sequenceProgram (program reverseAssignments)
  NLAPolynomialReverseMachine.reverseProgram

def rootProgram (radix : ℕ) : Program :=
  sequenceProgram (sequenceProgram (expEntry radix) reverseEntry) (program finishAssignments)

def workspaceEnd (radix k B : ℕ) : ℕ :=
  NLAPolynomialExpLayout.workspaceEnd radix (2^(Nat.clog 2 (k+1))) (B+4*(k+1))

def rootClock (radix k : ℕ) : ℕ := NLAPolynomialExpExecution.expClock radix (k+1) (k+1)+11*(k+1)+31

theorem assignment_lengths : expAssignments.length=13 ∧ reverseAssignments.length=4 ∧
    finishAssignments.length=3 := by simp [expAssignments,reverseAssignments,finishAssignments]

theorem exp_setup_values (k B : ℕ) (s : MachineState)
    (hk : s.indices 32009=k) (hB : s.indices 16=B) :
    let t:=run expAssignments {s with pc:=0}
    t.indices 0=k+1 ∧ t.indices 1=k+1 ∧ t.indices 15=B ∧
      t.indices 16=B+2*(k+1) ∧ t.indices 17=B+4*(k+1) ∧
      t.indices 32013=0 ∧ t.indices 32022=k+1 ∧ t.indices 32024=B ∧
      t.indices 32025=B+2*(k+1) ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32013,32014,32015,32022,32024,32023,32025,32026,0,1,15,16,17] →
        t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [expAssignments,run,applyAssignment,destination,value,hk,hB,Nat.mul_comm] <;> omega)
  | (intro i hi;apply run_index_outside;intro a ha
     simp [expAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem reverse_setup_values (K B frontier : ℕ) (s : MachineState)
    (hK : s.indices 32022=K) (hB : s.indices 32024=B)
    (hOut : s.indices 32025=B+2*K) (hFront : s.indices 5018=frontier) (hZero : s.indices 32013=0) :
    let t:=run reverseAssignments {s with pc:=0}
    t.indices 0=K ∧ t.indices 15=B+2*K ∧ t.indices 16=B ∧
      t.indices 32027=frontier ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32027,0,15,16] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [reverseAssignments,run,applyAssignment,destination,value,hK,hB,hOut,hFront,hZero])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [reverseAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem finish_setup_values (K B frontier : ℕ) (s : MachineState)
    (hK : s.indices 32022=K) (hB : s.indices 32024=B)
    (hFront : s.indices 32027=frontier) (hZero : s.indices 32013=0) :
    let t:=run finishAssignments {s with pc:=0}
    t.indices 0=K ∧ t.indices 16=B ∧ t.indices 17=frontier ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[0,16,17] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [finishAssignments,run,applyAssignment,destination,value,hK,hB,hFront,hZero])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [finishAssignments] at ha
     rcases ha with rfl|rfl|rfl <;> simp_all [destination])

end NLABalancedRecoveryExpReverseProgram
end

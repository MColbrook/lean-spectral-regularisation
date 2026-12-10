module

public import SpectralRegularisation.Implementation.PolynomialExpProgramWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialExpProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b<28)
    (hBlock : block k b=call k b next (program assignments)) (s : MachineState) (hpc : s.pc=address k b) :
    execute (rootProgram k) (assignments.length+1) s=some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory=s.memory := run_memory assignments {s with pc := 0}

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers=s.registers := run_reals assignments {s with pc := 0}

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hNot : ∀ a∈assignments, r≠destination a) :
    (prepared k b next assignments s).indices r=s.indices r := run_index_outside assignments {s with pc := 0} r hNot

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 5000=s.indices 0 ∧
    (run cacheAssignments s).indices 5001=s.indices 1 ∧
    (run cacheAssignments s).indices 5002=s.indices 15 ∧
    (run cacheAssignments s).indices 5003=s.indices 16 ∧
    (run cacheAssignments s).indices 5004=s.indices 17 := by
  simp [cacheAssignments,run,applyAssignment,destination,value]

theorem layout_values (k : ℕ) (s : MachineState) :
    (run (layoutAssignments k) s).indices 5010=s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5011=s.indices 100 ∧
    (run (layoutAssignments k) s).indices 5013=2*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5014=s.indices 5004+2*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5015=s.indices 5004+4*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5016=s.indices 5004+6*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5017=s.indices 5004+(67*k+10)*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5018=s.indices 5004+(201*k+28)*s.indices 103 ∧
    (run (layoutAssignments k) s).indices 5019=0 ∧
    (run (layoutAssignments k) s).indices 5020=1 ∧
    (run (layoutAssignments k) s).indices 0=s.indices 103 ∧
    (run (layoutAssignments k) s).indices 1=s.indices 5000 ∧
    (run (layoutAssignments k) s).indices 16=s.indices 5002 ∧
    (run (layoutAssignments k) s).indices 17=s.indices 5004 := by
  simp [layoutAssignments,run,applyAssignment,destination,value,Nat.mul_comm]
  omega

theorem round_values (s : MachineState) :
    (run logAssignments s).indices 0=s.indices 5010 ∧
    (run logAssignments s).indices 1=s.indices 5010 ∧
    (run logAssignments s).indices 15=s.indices 5014 ∧
    (run logAssignments s).indices 16=s.indices 5015 ∧
    (run logAssignments s).indices 17=s.indices 5017 ∧
    (run axpyAssignments s).indices 0=s.indices 5010 ∧
    (run axpyAssignments s).indices 16=s.indices 5004 ∧
    (run axpyAssignments s).indices 17=s.indices 5015 ∧
    (run correctionAssignments s).indices 0=s.indices 5010 ∧
    (run correctionAssignments s).indices 15=s.indices 5015 ∧
    (run padAssignments s).indices 0=s.indices 5010 ∧
    (run padAssignments s).indices 1=s.indices 5010 ∧
    (run padAssignments s).indices 16=s.indices 5016 ∧
    (run padAssignments s).indices 17=s.indices 5014 := by
  simp [logAssignments,axpyAssignments,correctionAssignments,padAssignments,run,applyAssignment,destination,value]

theorem product_values (s : MachineState) (hTwice : s.indices 5013=2*s.indices 5010) :
    (run productAssignments s).indices 0=s.indices 5010 ∧
    (run productAssignments s).indices 1=s.indices 5010 ∧
    (run productAssignments s).indices 15=s.indices 5014 ∧
    (run productAssignments s).indices 16=s.indices 5015 ∧
    (run productAssignments s).indices 17=s.indices 5016 ∧
    (run productAssignments s).indices 18=s.indices 5016+4*s.indices 5010 := by
  simp [productAssignments,run,applyAssignment,destination,value,hTwice]
  omega

theorem small_values (s : MachineState) :
    (run zeroAssignments s).indices 0=s.indices 5013 ∧
    (run zeroAssignments s).indices 16=s.indices 5014 ∧
    (run firstIncrementAssignments s).indices 15=s.indices 5014 ∧
    (run correctionIncrementAssignments s).indices 15=s.indices 5015 ∧
    (run advanceAssignments s).indices 5019=s.indices 5019+s.indices 5020 ∧
    (run finalPadAssignments s).indices 0=s.indices 5001 ∧
    (run finalPadAssignments s).indices 1=s.indices 5001 ∧
    (run finalPadAssignments s).indices 16=s.indices 5014 ∧
    (run finalPadAssignments s).indices 17=s.indices 5003 ∧
    (run returnAssignments s).indices 0=s.indices 5001 ∧
    (run returnAssignments s).indices 16=s.indices 5003 := by
  simp [zeroAssignments,firstIncrementAssignments,correctionIncrementAssignments,advanceAssignments,
    finalPadAssignments,returnAssignments,run,applyAssignment,destination,value]

theorem setup_high_frame (k b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments=cacheAssignments ∨ assignments=layoutAssignments k ∨ assignments=zeroAssignments ∨
      assignments=firstIncrementAssignments ∨ assignments=logAssignments ∨ assignments=axpyAssignments ∨
      assignments=correctionIncrementAssignments ∨ assignments=correctionAssignments ∨ assignments=productAssignments ∨
      assignments=padAssignments ∨ assignments=advanceAssignments ∨ assignments=finalPadAssignments ∨
      assignments=returnAssignments) :
    ∀ r, 5050≤r → (prepared k b next assignments s).indices r=s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,layoutAssignments,zeroAssignments,firstIncrementAssignments,logAssignments,
      axpyAssignments,correctionIncrementAssignments,correctionAssignments,productAssignments,padAssignments,
      advanceAssignments,finalPadAssignments,returnAssignments,destination] <;> omega

end NLAPolynomialExpSetup

module

/- Attributed source port of PolynomialInterpolationSetupWork; original pinned source SHA256 0cce2a61f1275153494a4c342a7a7718336600c35a3ab652abf142503d4de191. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientPolynomialInterpolationProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b<11)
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
    (run cacheAssignments s).indices 4000=s.indices 0 ∧
    (run cacheAssignments s).indices 4001=s.indices 15 ∧
    (run cacheAssignments s).indices 4002=s.indices 16 ∧
    (run cacheAssignments s).indices 4003=s.indices 17 := by
  simp [cacheAssignments,run,applyAssignment,destination,value]

theorem derivative_values (k : ℕ) (s : MachineState) :
    (run (derivativeAssignments k) s).indices 4004=s.indices 2201 ∧
    (run (derivativeAssignments k) s).indices 4005=s.indices 2202 ∧
    (run (derivativeAssignments k) s).indices 4006=s.indices 2205 ∧
    (run (derivativeAssignments k) s).indices 4007=s.indices 2206 ∧
    (run (derivativeAssignments k) s).indices 4008=67*k+4 ∧
    (run (derivativeAssignments k) s).indices 4010=s.indices 2206+(67*k+4)*s.indices 2205 ∧
    (run (derivativeAssignments k) s).indices 0=s.indices 2205 ∧
    (run (derivativeAssignments k) s).indices 15=s.indices 2206 ∧
    (run (derivativeAssignments k) s).indices 16=s.indices 2206+(67*k+4)*s.indices 2205 := by
  simp [derivativeAssignments,run,applyAssignment,destination,value]

theorem multipoint_values (s : MachineState) :
    (run multipointAssignments s).indices 4011=2 ∧
    (run multipointAssignments s).indices 4013=2*s.indices 4004 ∧
    (run multipointAssignments s).indices 4012=s.indices 4010+2*s.indices 4004 ∧
    (run multipointAssignments s).indices 0=s.indices 4004 ∧
    (run multipointAssignments s).indices 1=s.indices 4000 ∧
    (run multipointAssignments s).indices 15=s.indices 4010 ∧
    (run multipointAssignments s).indices 16=s.indices 4001 ∧
    (run multipointAssignments s).indices 17=s.indices 4010+2*s.indices 4004 := by
  simp [multipointAssignments,run,applyAssignment,destination,value]

theorem weight_values (k : ℕ) (s : MachineState) :
    (run (weightAssignments k) s).indices 4014=s.indices 2636 ∧
    (run (weightAssignments k) s).indices 4015=s.indices 2636+s.indices 4013 ∧
    (run (weightAssignments k) s).indices 4016=s.indices 4013+s.indices 4011 ∧
    (run (weightAssignments k) s).indices 4017=134*k+24 ∧
    (run (weightAssignments k) s).indices 4019=s.indices 2636+s.indices 4013+(134*k+24)*(s.indices 4013+s.indices 4011) ∧
    (run (weightAssignments k) s).indices 0=s.indices 4000 ∧
    (run (weightAssignments k) s).indices 15=s.indices 4002 ∧
    (run (weightAssignments k) s).indices 16=s.indices 2636 ∧
    (run (weightAssignments k) s).indices 17=s.indices 2636+s.indices 4013+(134*k+24)*(s.indices 4013+s.indices 4011) := by
  simp [weightAssignments,run,applyAssignment,destination,value]

theorem weighted_values (s : MachineState) :
    (run weightedAssignments s).indices 4020=s.indices 4011*s.indices 4000 ∧
    (run weightedAssignments s).indices 4021=s.indices 4019+s.indices 4011*s.indices 4000 ∧
    (run weightedAssignments s).indices 0=s.indices 4000 ∧
    (run weightedAssignments s).indices 15=s.indices 4001 ∧
    (run weightedAssignments s).indices 16=s.indices 4019 ∧
    (run weightedAssignments s).indices 17=s.indices 4019+s.indices 4011*s.indices 4000 := by
  simp [weightedAssignments,run,applyAssignment,destination,value]

theorem setup_high_frame (k b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments=cacheAssignments ∨ assignments=derivativeAssignments k ∨ assignments=multipointAssignments ∨
      assignments=weightAssignments k ∨ assignments=weightedAssignments) :
    ∀ r, 4040≤r → (prepared k b next assignments s).indices r=s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,derivativeAssignments,multipointAssignments,weightAssignments,weightedAssignments,destination] <;> omega

end NLAFFTClientPolynomialInterpolationSetup

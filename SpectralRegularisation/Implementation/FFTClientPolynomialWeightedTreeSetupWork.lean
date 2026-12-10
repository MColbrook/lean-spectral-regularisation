module

/- Attributed source port of PolynomialWeightedTreeSetupWork; original pinned source SHA256 1d31b1755b66a5d239dfce9736ed7ac5a20876a9962fc01a94d2efcc4f3bbb5f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientPolynomialWeightedTreeProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b < 13)
    (hBlock : block k b=call k b next (program assignments)) (s : MachineState) (hpc : s.pc=address k b) :
    execute (rootProgram k) (assignments.length+1) s=some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory=s.memory := by
  exact run_memory assignments {s with pc := 0}

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers=s.registers := by
  exact run_reals assignments {s with pc := 0}

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hNot : ∀ a ∈ assignments, r ≠ destination a) :
    (prepared k b next assignments s).indices r=s.indices r := by
  apply run_index_outside
  exact hNot

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 3100=s.indices 0 ∧
    (run cacheAssignments s).indices 3101=s.indices 15 ∧
    (run cacheAssignments s).indices 3102=s.indices 16 ∧
    (run cacheAssignments s).indices 3103=s.indices 17 := by
  simp [cacheAssignments,run,applyAssignment,destination,value]

theorem leaf_values (k : ℕ) (s : MachineState) :
    (run (leafAssignments k) s).indices 3104=s.indices 2201 ∧
    (run (leafAssignments k) s).indices 3105=s.indices 2202 ∧
    (run (leafAssignments k) s).indices 3106=67*k+4 ∧
    (run (leafAssignments k) s).indices 3107=2*(67*k+4) ∧
    (run (leafAssignments k) s).indices 3108=1 ∧ (run (leafAssignments k) s).indices 3109=2 ∧
    (run (leafAssignments k) s).indices 3111=s.indices 2206+(67*k+4)*s.indices 2205 ∧
    (run (leafAssignments k) s).indices 2048=s.indices 3100 ∧
    (run (leafAssignments k) s).indices 2049=s.indices 2201 ∧
    (run (leafAssignments k) s).indices 2050=s.indices 3102 ∧
    (run (leafAssignments k) s).indices 2051=s.indices 2206+(67*k+4)*s.indices 2205 ∧
    (run (leafAssignments k) s).indices 2055=(2*(67*k+4))*2 := by
  simp [leafAssignments,run,applyAssignment,destination,value]

theorem loop_values (s : MachineState) :
    (run loopAssignments s).indices 3112=0 ∧ (run loopAssignments s).indices 3113=s.indices 3104 ∧
    (run loopAssignments s).indices 3114=2 ∧ (run loopAssignments s).indices 3115=s.indices 3103 ∧
    (run loopAssignments s).indices 3116=s.indices 3111 ∧
    (run loopAssignments s).indices 3117=s.indices 3106*2 ∧
    (run loopAssignments s).indices 3118=s.indices 3107*2 ∧
    (run loopAssignments s).indices 3120=s.indices 3111+s.indices 3104*(s.indices 3107*2) := by
  simp [loopAssignments,run,applyAssignment,destination,value]

theorem half_values (s : MachineState) : (run halfAssignments s).indices 64=s.indices 3113 := by
  simp [halfAssignments,run,applyAssignment,destination,value]

theorem parent_values (s : MachineState) :
    (run parentAssignments s).indices 3000=s.indices 66 ∧
    (run parentAssignments s).indices 3001=s.indices 3114 ∧
    (run parentAssignments s).indices 3002=s.indices 3116 ∧
    (run parentAssignments s).indices 3003=s.indices 3115 ∧
    (run parentAssignments s).indices 3004=s.indices 3120 ∧
    (run parentAssignments s).indices 3005=s.indices 3118 ∧
    (run parentAssignments s).indices 3006=s.indices 3117 ∧
    (run parentAssignments s).indices 3121=s.indices 3114+s.indices 3114-s.indices 3108 ∧
    (run parentAssignments s).indices 3122=s.indices 3107*(s.indices 3114+s.indices 3114-s.indices 3108) ∧
    (run parentAssignments s).indices 3007=s.indices 3107*(s.indices 3114+s.indices 3114-s.indices 3108) ∧
    (run parentAssignments s).indices 3123=s.indices 3106*(s.indices 3114+s.indices 3114-s.indices 3108) ∧
    (run parentAssignments s).indices 3124=s.indices 3115+s.indices 3113*s.indices 3117 := by
  simp [parentAssignments,run,applyAssignment,destination,value]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 3113=s.indices 3008 ∧
    (run advanceAssignments s).indices 3114=s.indices 3121 ∧
    (run advanceAssignments s).indices 3115=s.indices 3124 ∧
    (run advanceAssignments s).indices 3116=s.indices 3120 ∧
    (run advanceAssignments s).indices 3117=s.indices 3123 ∧
    (run advanceAssignments s).indices 3118=s.indices 3122 ∧
    (run advanceAssignments s).indices 3120=s.indices 3120+s.indices 3008*s.indices 3122 := by
  simp [advanceAssignments,run,applyAssignment,destination,value]

end NLAFFTClientPolynomialWeightedTreeSetup

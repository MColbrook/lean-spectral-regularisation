module

/- Attributed source port of PolynomialProductTreeRootSetupWork; original pinned source SHA256 3c8e81f91dd0d2be9d9b27a037a02e61196c6f6eef764fa57685dd34aeca9b88. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientPolynomialProductTreeRootProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b < 13)
    (hBlock : block k b = call k b next (program assignments)) (s : MachineState)
    (hpc : s.pc = address k b) :
    execute (rootProgram k) (assignments.length+1) s = some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory = s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers = s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hOut : ∀ a ∈ assignments, r ≠ destination a) :
    (prepared k b next assignments s).indices r = s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside assignments {s with pc := 0} r hOut

theorem setup_high_frame (k b next r : ℕ) (assignments : List Assignment) (s : MachineState) (hr : 2230 ≤ r)
    (hWhich : assignments = cacheAssignments ∨ assignments = leafAssignments k ∨ assignments = loopAssignments ∨
      assignments = halfAssignments ∨ assignments = parentAssignments ∨ assignments = advanceAssignments) :
    (prepared k b next assignments s).indices r = s.indices r := by
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,leafAssignments,loopAssignments,halfAssignments,parentAssignments,advanceAssignments,destination] <;> omega

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 2200 = s.indices 0 ∧
    (run cacheAssignments s).indices 2210 = s.indices 15 ∧
    (run cacheAssignments s).indices 2211 = s.indices 17 ∧
    (run cacheAssignments s).indices 1004 = s.indices 0 := by
  simp [run,cacheAssignments,applyAssignment,destination,value]

theorem leaf_values (k : ℕ) (s : MachineState) :
    (run (leafAssignments k) s).indices 2201 = s.indices 64 ∧
    (run (leafAssignments k) s).indices 2202 = s.indices 65 ∧
    (run (leafAssignments k) s).indices 2212 = 67*k+4 ∧
    (run (leafAssignments k) s).indices 2215 = 1 ∧
    (run (leafAssignments k) s).indices 2216 = 2 ∧
    (run (leafAssignments k) s).indices 2207 = 2*(67*k+4) ∧
    (run (leafAssignments k) s).indices 2048 = s.indices 2200 ∧
    (run (leafAssignments k) s).indices 2049 = s.indices 64 ∧
    (run (leafAssignments k) s).indices 2050 = s.indices 2210 ∧
    (run (leafAssignments k) s).indices 2051 = s.indices 2211 ∧
    (run (leafAssignments k) s).indices 2055 = 2*(67*k+4) := by
  simp [run,leafAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem loop_values (s : MachineState) :
    (run loopAssignments s).indices 2203 = 0 ∧
    (run loopAssignments s).indices 2204 = s.indices 2201 ∧
    (run loopAssignments s).indices 2205 = 2 ∧
    (run loopAssignments s).indices 2206 = s.indices 2211 ∧
    (run loopAssignments s).indices 2208 = s.indices 2211+s.indices 2201*s.indices 2207 := by
  simp [run,loopAssignments,applyAssignment,destination,value]

theorem half_values (s : MachineState) : (run halfAssignments s).indices 64 = s.indices 2204 := by
  simp [run,halfAssignments,applyAssignment,destination,value]

theorem parent_values (s : MachineState) :
    (run parentAssignments s).indices 2080 = s.indices 66 ∧
    (run parentAssignments s).indices 2081 = s.indices 2205 ∧
    (run parentAssignments s).indices 2082 = s.indices 2206 ∧
    (run parentAssignments s).indices 2083 = s.indices 2208 ∧
    (run parentAssignments s).indices 2084 = s.indices 2207 ∧
    (run parentAssignments s).indices 2213 = 2*s.indices 2205-s.indices 2215 ∧
    (run parentAssignments s).indices 2214 = s.indices 2212*(2*s.indices 2205-s.indices 2215) ∧
    (run parentAssignments s).indices 2085 = s.indices 2212*(2*s.indices 2205-s.indices 2215) := by
  simp [run,parentAssignments,applyAssignment,destination,value,two_mul]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 2204 = s.indices 2086 ∧
    (run advanceAssignments s).indices 2205 = s.indices 2213 ∧
    (run advanceAssignments s).indices 2206 = s.indices 2208 ∧
    (run advanceAssignments s).indices 2207 = s.indices 2214 ∧
    (run advanceAssignments s).indices 2208 = s.indices 2208+s.indices 2086*s.indices 2214 := by
  simp [run,advanceAssignments,applyAssignment,destination,value]

end NLAFFTClientPolynomialProductTreeRootSetup

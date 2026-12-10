module

/- Attributed source port of PolynomialMultipointSetupWork; original pinned source SHA256 81d02f8458792bed01c6dfe7f38756030a15b83a22a71d9e2376a519f73374e0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientPolynomialMultipointProgram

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

theorem setup_high_frame (k b next r : ℕ) (assignments : List Assignment) (s : MachineState) (hr : 2700 ≤ r)
    (hWhich : assignments = cacheAssignments ∨ assignments = allocationAssignments k ∨ assignments = loopAssignments ∨
      assignments = halfAssignments ∨ assignments = levelAssignments ∨ assignments = advanceAssignments) :
    (prepared k b next assignments s).indices r = s.indices r := by
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,allocationAssignments,loopAssignments,halfAssignments,levelAssignments,advanceAssignments,destination] <;> omega

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 2600 = s.indices 0 ∧
    (run cacheAssignments s).indices 2601 = s.indices 1 ∧
    (run cacheAssignments s).indices 2602 = s.indices 15 ∧
    (run cacheAssignments s).indices 2603 = s.indices 16 ∧
    (run cacheAssignments s).indices 2604 = s.indices 17 ∧
    (run cacheAssignments s).indices 0 = s.indices 1 ∧
    (run cacheAssignments s).indices 15 = s.indices 16 := by
  simp [run,cacheAssignments,applyAssignment,destination,value]

theorem allocation_values (k : ℕ) (s : MachineState) :
    (run (allocationAssignments k) s).indices 2605 = s.indices 2201 ∧
    (run (allocationAssignments k) s).indices 2606 = s.indices 2202 ∧
    (run (allocationAssignments k) s).indices 2607 = s.indices 2206 ∧
    (run (allocationAssignments k) s).indices 2608 = 67*k+4 ∧
    (run (allocationAssignments k) s).indices 2609 = s.indices 2206+s.indices 2205*(67*k+4) ∧
    (run (allocationAssignments k) s).indices 2614 = 2*s.indices 2201 ∧
    (run (allocationAssignments k) s).indices 2616 = s.indices 2206+s.indices 2205*(67*k+4)+
      (s.indices 2202+1)*(2*s.indices 2201) ∧
    (run (allocationAssignments k) s).indices 2617 = s.indices 2600+s.indices 2201+2 ∧
    (run (allocationAssignments k) s).indices 2620 = s.indices 2206+s.indices 2205*(67*k+4)+
      (s.indices 2202+1)*(2*s.indices 2201)+(134*k+24)*(s.indices 2600+s.indices 2201+2) ∧
    (run (allocationAssignments k) s).indices 2300 = s.indices 2600 ∧
    (run (allocationAssignments k) s).indices 2301 = s.indices 2205 ∧
    (run (allocationAssignments k) s).indices 2302 = s.indices 2602 ∧
    (run (allocationAssignments k) s).indices 2303 = s.indices 2206 ∧
    (run (allocationAssignments k) s).indices 2304 = s.indices 2206+s.indices 2205*(67*k+4)+
      (s.indices 2202+1)*(2*s.indices 2201) ∧
    (run (allocationAssignments k) s).indices 2305 = s.indices 2201 ∧
    (run (allocationAssignments k) s).indices 2306 = s.indices 2206+s.indices 2205*(67*k+4) := by
  simp [run,allocationAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem loop_values (s : MachineState) :
    (run loopAssignments s).indices 2630 = 0 ∧
    (run loopAssignments s).indices 2631 = s.indices 2606 ∧
    (run loopAssignments s).indices 2632 = 1 ∧
    (run loopAssignments s).indices 2633 = s.indices 2605 ∧
    (run loopAssignments s).indices 2634 = 1 ∧
    (run loopAssignments s).indices 2635 = s.indices 2607 ∧
    (run loopAssignments s).indices 2636 = s.indices 2609 ∧
    (run loopAssignments s).indices 2637 = s.indices 2609+s.indices 2614 ∧
    (run loopAssignments s).indices 2638 = 2 := by
  simp [run,loopAssignments,applyAssignment,destination,value]

theorem half_values (s : MachineState) : (run halfAssignments s).indices 64 = s.indices 2633 := by
  simp [run,halfAssignments,applyAssignment,destination,value]

theorem level_values (s : MachineState) :
    (run levelAssignments s).indices 2640 = s.indices 66 ∧
    (run levelAssignments s).indices 2641 = s.indices 2634*s.indices 2638 ∧
    (run levelAssignments s).indices 2643 = s.indices 2608*(s.indices 66+s.indices 2632) ∧
    (run levelAssignments s).indices 2645 = s.indices 2635-
      (s.indices 2634*s.indices 2638)*(s.indices 2608*(s.indices 66+s.indices 2632)) ∧
    (run levelAssignments s).indices 2480 = s.indices 2634 ∧
    (run levelAssignments s).indices 2481 = s.indices 66 ∧
    (run levelAssignments s).indices 2482 = s.indices 2636 ∧
    (run levelAssignments s).indices 2483 = s.indices 2635-
      (s.indices 2634*s.indices 2638)*(s.indices 2608*(s.indices 66+s.indices 2632)) ∧
    (run levelAssignments s).indices 2484 = s.indices 2637 ∧
    (run levelAssignments s).indices 2485 = s.indices 2616 ∧
    (run levelAssignments s).indices 2486 = s.indices 2608*(s.indices 66+s.indices 2632) := by
  simp [run,levelAssignments,applyAssignment,destination,value]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 2633 = s.indices 2640 ∧
    (run advanceAssignments s).indices 2634 = s.indices 2641 ∧
    (run advanceAssignments s).indices 2635 = s.indices 2645 ∧
    (run advanceAssignments s).indices 2636 = s.indices 2637 ∧
    (run advanceAssignments s).indices 2637 = s.indices 2637+s.indices 2614 := by
  simp [run,advanceAssignments,applyAssignment,destination,value]

end NLAFFTClientPolynomialMultipointSetup

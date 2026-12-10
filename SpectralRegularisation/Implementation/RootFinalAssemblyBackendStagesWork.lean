module

public import SpectralRegularisation.Implementation.RootFinalAssemblyArgumentsWork
public import SpectralRegularisation.Implementation.ExternalUniformInverseBackendWork
public import SpectralRegularisation.Implementation.ExternalUniformMatrixBackendWork

@[expose] public section

/-! Concrete callee executions behind charged ordinary argument setups.
The backend specifications are discharged by their fixed-program existence
theorems in the final client. No trace, inverse, product or future clock is
a runtime input. Prefix frames avoid assuming an unverified workspace cap.
Existing copy/matrix/inverse and sequence proofs are attributed reuse.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalAssemblyBackendStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLARootFinalAssemblyArguments NLAMatrixMemoryRefinement NLAMatrixRootSetup
open NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAUniformGramInverseRoot

theorem copy_with_arguments (xs : List Assignment) (count source output : ℕ)
    (s : MachineState) (hpc : s.pc = 0)
    (hArgs : (entryState xs s).indices 0 = count ∧
      (entryState xs s).indices 15 = source ∧ (entryState xs s).indices 16 = output)
    (hDestinations : ∀ a ∈ xs, destination a < 50000)
    (hSeparate : output+count ≤ source ∨ source+count ≤ output) :
    ∃ ticks final, execute (configuredProgram xs copyWordsProgram) ticks s = some final ∧
      Halted (configuredProgram xs copyWordsProgram) final ∧
      ticks ≤ xs.length+1+(6*count+6) ∧
      (∀ j < count, final.memory (output+j) = s.memory (source+j)) ∧
      (∀ x, x < output ∨ output+count ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 50000 ≤ i → final.indices i = s.indices i) := by
  obtain ⟨t,f,hRun,hHalt,hWords,hFrame,_,hNat,hTime⟩ :=
    copyWordsProgram_correct count source output (entryState xs s) rfl
      hArgs.1 hArgs.2.1 hArgs.2.2 hSeparate
  refine ⟨xs.length+1+t,relocateState (program xs).length f,
    configured_execute xs copyWordsProgram s f t hpc hRun,
    configured_halted xs copyWordsProgram f hHalt,by omega,?_,?_,?_⟩
  · simpa only [relocated_memory,entry_memory] using hWords
  · simpa only [relocated_memory,entry_memory] using hFrame
  · intro i hi
    change f.indices i = s.indices i
    rw [hNat i (by omega)]
    exact argument_high_frame xs hDestinations s i hi

theorem product_with_arguments (p : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformMatrixBackend.StandaloneSpec p q R 3 C)
    (xs : List Assignment) (n a b output protectedEnd : ℕ) (s : MachineState)
    (hpc : s.pc = 0)
    (hArgs : (entryState xs s).indices 1004 = n ∧
      (entryState xs s).indices 1005 = a ∧ (entryState xs s).indices 1006 = b ∧
      (entryState xs s).indices 1007 = output)
    (hDestinations : ∀ z ∈ xs, destination z < 50000)
    (hPrefix : protectedEnd ≤ rawEnd n a b output) :
    ∃ ticks final, execute (configuredProgram xs p) ticks s = some final ∧
      Halted (configuredProgram xs p) final ∧
      (ticks:ℝ) ≤ ((xs.length+1:ℕ):ℝ)+C*((max 1 n:ℕ):ℝ)^(3:ℝ) ∧
      readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
      (∀ x, x < protectedEnd → (x < output ∨ output+2*n*n ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 50000 ≤ i → final.indices i = s.indices i) := by
  obtain ⟨t,f,hRun,hHalt,_,hProduct,hTime,hFrame,hNat,_⟩ :=
    hSpec n a b output (entryState xs s) rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2
  refine ⟨xs.length+1+t,relocateState (program xs).length f,
    configured_execute xs p s f t hpc hRun,configured_halted xs p f hHalt,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_comm] using
      add_le_add_left hTime ((xs.length+1:ℕ):ℝ)
  · simpa only [relocated_memory,entry_memory] using hProduct
  · intro x hx hOutside
    have hx' : x < rawEnd n a b output := lt_of_lt_of_le hx hPrefix
    simpa only [relocated_memory,entry_memory] using hFrame x hOutside (Or.inl hx')
  · intro i hi
    change f.indices i = s.indices i
    rw [hNat i (by omega)]
    exact argument_high_frame xs hDestinations s i hi

theorem inverse_with_arguments (p : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec p q R 3 C)
    (xs : List Assignment) (n a output protectedEnd : ℕ) (s : MachineState)
    (hpc : s.pc = 0)
    (hArgs : (entryState xs s).indices 1300 = n ∧
      (entryState xs s).indices 1301 = a ∧ (entryState xs s).indices 1302 = output)
    (hDestinations : ∀ z ∈ xs, destination z < 50000)
    (hUnit : IsUnit (readMatrix s.memory a n))
    (hPrefix : protectedEnd ≤ freshBase n a output) :
    ∃ ticks final, execute (configuredProgram xs p) ticks s = some final ∧
      Halted (configuredProgram xs p) final ∧
      (ticks:ℝ) ≤ ((xs.length+1:ℕ):ℝ)+C*((max 1 n:ℕ):ℝ)^(3:ℝ) ∧
      readMatrix final.memory output n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory output n = 1 ∧
      (∀ x, x < protectedEnd → (x < output ∨ output+2*n*n ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 50000 ≤ i → final.indices i = s.indices i) := by
  have hUnit' : IsUnit (readMatrix (entryState xs s).memory a n) := by
    simpa only [entry_memory] using hUnit
  obtain ⟨t,f,hRun,hHalt,_,hTime,hLeft,hRight,hFrame,hNat,_⟩ :=
    hSpec n a output (entryState xs s) rfl hArgs.1 hArgs.2.1 hArgs.2.2 hUnit'
  refine ⟨xs.length+1+t,relocateState (program xs).length f,
    configured_execute xs p s f t hpc hRun,configured_halted xs p f hHalt,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_comm] using
      add_le_add_left hTime ((xs.length+1:ℕ):ℝ)
  · simpa only [relocated_memory,entry_memory] using hLeft
  · simpa only [relocated_memory,entry_memory] using hRight
  · intro x hx hOutside
    have hx' : x < freshBase n a output := lt_of_lt_of_le hx hPrefix
    simpa only [relocated_memory,entry_memory] using hFrame x hOutside (Or.inl hx')
  · intro i hi
    change f.indices i = s.indices i
    rw [hNat i (by omega)]
    exact argument_high_frame xs hDestinations s i hi

end NLARootFinalAssemblyBackendStages
end

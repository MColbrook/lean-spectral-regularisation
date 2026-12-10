module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Ordinary argument setup for the final assembler. Parameters named
`...Register` below are static register numbers; the final code instantiates
them with fixed literals. Runtime sizes and addresses are their stored words.
Every setup operation and inter-program jump is charged. The local composition
lemma is reused only after a concrete callee execution has been derived.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalAssemblyArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryStageSequence

def entryState (xs : List Assignment) (s : MachineState) : MachineState :=
  {run xs s with pc := 0}

def configuredProgram (xs : List Assignment) (callee : Program) : Program :=
  sequenceProgram (program xs) callee

def copyArguments (countRegister sourceRegister destinationRegister : ℕ) : List Assignment :=
  [.add 0 countRegister 50050, .add 15 sourceRegister 50050,
   .add 16 destinationRegister 50050]

def inverseArguments : List Assignment :=
  [.add 1300 50000 50050, .add 1301 50025 50050, .add 1302 50019 50050]

def matrixArguments (leftRegister rightRegister outputRegister : ℕ) : List Assignment :=
  [.add 1004 50000 50050, .add 1005 leftRegister 50050,
   .add 1006 rightRegister 50050, .add 1007 outputRegister 50050]

def subtractArguments : List Assignment :=
  [.add 0 50006 50050, .add 15 50023 50050,
   .add 16 50016 50050, .add 17 50050 50050]

def copyBasisOutputArguments : List Assignment :=
  [.add 0 50006 50050, .add 15 50017 50050, .add 16 50006 50005]

def copyInverseOutputArguments : List Assignment :=
  [.add 0 50006 50050, .add 15 50019 50050, .add 16 50007 50005]

theorem entry_pc (xs : List Assignment) (s : MachineState) :
    (entryState xs s).pc = 0 := by rfl

theorem entry_memory (xs : List Assignment) (s : MachineState) :
    (entryState xs s).memory = s.memory := run_memory xs s

theorem entry_reals (xs : List Assignment) (s : MachineState) :
    (entryState xs s).registers = s.registers := run_reals xs s

theorem configured_execute (xs : List Assignment) (callee : Program)
    (s final : MachineState) (ticks : ℕ) (hpc : s.pc = 0)
    (hCallee : execute callee ticks (entryState xs s) = some final) :
    execute (configuredProgram xs callee) (xs.length+1+ticks) s =
      some (relocateState (program xs).length final) := by
  obtain ⟨hRun,hHalt,_⟩ := program_correct xs s hpc
  exact execute_sequence (program xs) callee s (run xs s) final
    xs.length ticks hRun hHalt hCallee

theorem configured_halted (xs : List Assignment) (callee : Program)
    (final : MachineState) (hHalt : Halted callee final) :
    Halted (configuredProgram xs callee) (relocateState (program xs).length final) :=
  halted_sequence (program xs) callee final hHalt

theorem relocated_memory (offset : ℕ) (s : MachineState) :
    (relocateState offset s).memory = s.memory := by rfl

theorem relocated_indices (offset : ℕ) (s : MachineState) :
    (relocateState offset s).indices = s.indices := by rfl

theorem relocated_reals (offset : ℕ) (s : MachineState) :
    (relocateState offset s).registers = s.registers := by rfl

theorem copy_arguments_values (countRegister sourceRegister destinationRegister : ℕ)
    (hCount : 50000 ≤ countRegister) (hSource : 50000 ≤ sourceRegister)
    (hDestination : 50000 ≤ destinationRegister) (s : MachineState)
    (hZero : s.indices 50050 = 0) :
    let t := entryState (copyArguments countRegister sourceRegister destinationRegister) s
    t.indices 0 = s.indices countRegister ∧ t.indices 15 = s.indices sourceRegister ∧
      t.indices 16 = s.indices destinationRegister := by
  simp (disch := omega) [entryState,copyArguments,run,applyAssignment,destination,value,
    Function.update_apply,hZero]

theorem inverse_arguments_values (s : MachineState) (hZero : s.indices 50050 = 0) :
    let t := entryState inverseArguments s
    t.indices 1300 = s.indices 50000 ∧ t.indices 1301 = s.indices 50025 ∧
      t.indices 1302 = s.indices 50019 := by
  simp [entryState,inverseArguments,run,applyAssignment,destination,value,hZero]

theorem matrix_arguments_values (leftRegister rightRegister outputRegister : ℕ)
    (hLeft : 50000 ≤ leftRegister) (hRight : 50000 ≤ rightRegister)
    (hOutput : 50000 ≤ outputRegister) (s : MachineState) (hZero : s.indices 50050 = 0) :
    let t := entryState (matrixArguments leftRegister rightRegister outputRegister) s
    t.indices 1004 = s.indices 50000 ∧ t.indices 1005 = s.indices leftRegister ∧
      t.indices 1006 = s.indices rightRegister ∧ t.indices 1007 = s.indices outputRegister := by
  simp (disch := omega) [entryState,matrixArguments,run,applyAssignment,destination,value,
    Function.update_apply,hZero]

theorem subtract_arguments_values (s : MachineState) (hZero : s.indices 50050 = 0) :
    let t := entryState subtractArguments s
    t.indices 0 = s.indices 50006 ∧ t.indices 15 = s.indices 50023 ∧
      t.indices 16 = s.indices 50016 ∧ t.indices 17 = 0 := by
  simp [entryState,subtractArguments,run,applyAssignment,destination,value,hZero]

theorem copy_basis_output_values (s : MachineState) (hZero : s.indices 50050 = 0) :
    let t := entryState copyBasisOutputArguments s
    t.indices 0 = s.indices 50006 ∧ t.indices 15 = s.indices 50017 ∧
      t.indices 16 = s.indices 50006+s.indices 50005 := by
  simp [entryState,copyBasisOutputArguments,run,applyAssignment,destination,value,hZero]

theorem copy_inverse_output_values (s : MachineState) (hZero : s.indices 50050 = 0) :
    let t := entryState copyInverseOutputArguments s
    t.indices 0 = s.indices 50006 ∧ t.indices 15 = s.indices 50019 ∧
      t.indices 16 = s.indices 50007+s.indices 50005 := by
  simp [entryState,copyInverseOutputArguments,run,applyAssignment,destination,value,hZero]

theorem argument_high_frame (xs : List Assignment)
    (hDestinations : ∀ a ∈ xs, destination a < 50000)
    (s : MachineState) (i : ℕ) (hi : 50000 ≤ i) :
    (entryState xs s).indices i = s.indices i := by
  apply run_index_outside
  intro a ha
  have := hDestinations a ha
  omega

theorem copy_arguments_destinations (c a b : ℕ) :
    ∀ z ∈ copyArguments c a b, destination z < 50000 := by
  simp [copyArguments,destination]

theorem inverse_arguments_destinations :
    ∀ z ∈ inverseArguments, destination z < 50000 := by
  simp [inverseArguments,destination]

theorem matrix_arguments_destinations (a b out : ℕ) :
    ∀ z ∈ matrixArguments a b out, destination z < 50000 := by
  simp [matrixArguments,destination]

theorem subtract_arguments_destinations :
    ∀ z ∈ subtractArguments, destination z < 50000 := by
  simp [subtractArguments,destination]

theorem copy_basis_output_destinations :
    ∀ z ∈ copyBasisOutputArguments, destination z < 50000 := by
  simp [copyBasisOutputArguments,destination]

theorem copy_inverse_output_destinations :
    ∀ z ∈ copyInverseOutputArguments, destination z < 50000 := by
  simp [copyInverseOutputArguments,destination]

end NLARootFinalAssemblyArguments
end

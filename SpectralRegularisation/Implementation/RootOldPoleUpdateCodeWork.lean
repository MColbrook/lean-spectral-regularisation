module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Literal ABI/allocation code for copying old B and accumulating the
actual stored real-weighted outer product. All constants are fixed before
the dimension, values and initial machine state. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleUpdateCode
open DeterministicSpectralRegularisation NLANaturalIndexCode

def endPointer (n frontier : ℕ) : ℕ := frontier+2*(n*n)

def setupAssignments : List Assignment := [
  .literal 106490 0,.add 106410 0 106490,.add 106400 31 106490,
  .mul 106412 106410 106410,.add 106413 106412 106412,
  .add 106401 106400 106413,.add 0 106412 106490,
  .add 15 91086 106490,.add 16 106400 106490]

def bridgeAssignments : List Assignment := [
  .add 0 106410 106490,.add 20 106410 106490,
  .add 16 106200 106490,.add 17 106400 106490]

def scalarProgram : Program := [.copy 8 106165 1,.halt]

def scalarState (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 8 (s.registers 106165)}

def finishAssignments : List Assignment :=
  [.add 0 106410 106490,.add 31 106401 106490]

theorem assignment_lengths : setupAssignments.length=9 ∧ bridgeAssignments.length=4 ∧
    scalarProgram.length=2 ∧ finishAssignments.length=2 := ⟨rfl,rfl,rfl,rfl⟩

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 106410=s.indices 0 ∧
      (run setupAssignments s).indices 106400=s.indices 31 ∧
      (run setupAssignments s).indices 106401=endPointer (s.indices 0) (s.indices 31) ∧
      (run setupAssignments s).indices 106490=0 ∧
      (run setupAssignments s).indices 0=s.indices 0*s.indices 0 ∧
      (run setupAssignments s).indices 15=s.indices 91086 ∧
      (run setupAssignments s).indices 16=s.indices 31 := by
  simp [setupAssignments,run,applyAssignment,destination,value,endPointer]
  omega

theorem setup_frame (s : MachineState) :
    (run setupAssignments s).memory=s.memory ∧ (run setupAssignments s).registers=s.registers ∧
      ∀ i,20 ≤ i → (i < 106400 ∨ 106500 ≤ i) → (run setupAssignments s).indices i=s.indices i := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i hi hPrivate
  apply run_index_outside
  intro a ha
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem bridge_values (s : MachineState) (hz : s.indices 106490=0) :
    (run bridgeAssignments s).indices 0=s.indices 106410 ∧
      (run bridgeAssignments s).indices 20=s.indices 106410 ∧
      (run bridgeAssignments s).indices 16=s.indices 106200 ∧
      (run bridgeAssignments s).indices 17=s.indices 106400 := by
  simp [bridgeAssignments,run,applyAssignment,destination,value,hz]

theorem bridge_frame (s : MachineState) :
    (run bridgeAssignments s).memory=s.memory ∧ (run bridgeAssignments s).registers=s.registers ∧
      ∀ i,i≠0 → i≠20 → i≠16 → i≠17 → (run bridgeAssignments s).indices i=s.indices i := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i h0 h20 h16 h17
  apply run_index_outside
  intro a ha
  simp only [bridgeAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> assumption

theorem scalar_correct (s : MachineState) (hp : s.pc=0) :
    execute scalarProgram 1 s=some (scalarState s) ∧ Halted scalarProgram (scalarState s) ∧
      (scalarState s).registers 8=s.registers 106165 := by
  simp [execute,step,Halted,scalarProgram,scalarState,hp]

theorem scalar_frame (s : MachineState) :
    (scalarState s).memory=s.memory ∧ (scalarState s).indices=s.indices ∧
      ∀ r,r≠8 → (scalarState s).registers r=s.registers r := by
  refine ⟨rfl,rfl,?_⟩
  intro r hr
  exact Function.update_of_ne hr _ _

theorem finish_values (s : MachineState) (hz : s.indices 106490=0) :
    (run finishAssignments s).indices 0=s.indices 106410 ∧
      (run finishAssignments s).indices 31=s.indices 106401 := by
  simp [finishAssignments,run,applyAssignment,destination,value,hz]

theorem finish_frame (s : MachineState) :
    (run finishAssignments s).memory=s.memory ∧ (run finishAssignments s).registers=s.registers ∧
      ∀ i,i≠0 → i≠31 → (run finishAssignments s).indices i=s.indices i := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i h0 h31
  apply run_index_outside
  intro a ha
  simp only [finishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp only [destination] <;> assumption

end NLARootOldPoleUpdateCode
end

module

public import SpectralRegularisation.Implementation.RootSeedComputedTargetBudgetWork

@[expose] public section

/-! Fixed executed target producer, controlled row update, and explicit
publication of its live frontier. The last two natural instructions protect
the new H34 allocation from later F construction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def advanceAssignments : List Assignment := [.literal 93200 0,.add 31 35 93200]
def advanceProgram : Program := program advanceAssignments

def sources : List Program := [NLARootSeedTargetPoleProgram.targetPoleProgram,
  NLARootSeedRowUpdateMachine.rowUpdateProgram,advanceProgram]

def size : ℕ := (sources.map List.length).sum
def targetRowProgram : Program := chainCode sources 0 size ++ [.halt]

def timeBudget (initial : MachineState) : ℝ := NLARootSeedTargetPoleProgram.timeBudget initial+
  ((500*(initial.indices 0+1)^2+5:ℕ):ℝ)

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 31=s.indices 35 ∧
      (run advanceAssignments s).indices 93200=0 := by
  simp [advanceAssignments,run,applyAssignment,destination,value]

theorem advance_frame (s : MachineState) (i : ℕ) (h31 : i ≠ 31) (hzero : i ≠ 93200) :
    (run advanceAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp only [destination] <;> assumption

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem target_row_halted (s : MachineState) (hp : s.pc=size) : Halted targetRowProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,targetRowProgram,hp] using h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (ht : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute targetRowProgram ticks initial=some {final with pc:=size} := by
  have hne : sources ≠ [] := by intro h; cases h
  exact NLARootChargedChainEndpoint.chain_executes sources size hne initial final ticks hp ht

end NLARootSeedTargetRowProgram
end

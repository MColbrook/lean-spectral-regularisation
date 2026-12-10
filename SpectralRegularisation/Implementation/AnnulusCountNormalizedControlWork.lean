module

/- Controlled fork of ROOT frozen control/setup proofs, attributed reuse.
   These statements refer to the separately versioned tail-count-normalized
   fixed program. Its early classified return is unchanged.
   Charged control/setup inside the fixed raw-polynomial triage program.
   The classified count is computed by its earlier query, not an input oracle.
   Whole polynomial semantics is established by the later composition. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAAnnulusCountBranchMachine NLAAnnulusCountNormalizedProgram

def branchReturned (radix tag : ℕ) (s : MachineState) : MachineState :=
  {branchState tag s with pc:=if 0 < tag then address radix 5 else address radix 2}

def prepared (radix : ℕ) (s : MachineState) : MachineState :=
  returned radix 3 (run setupAssignments {s with pc:=0})

theorem branchReturned_frames (radix tag : ℕ) (s : MachineState) :
    (branchReturned radix tag s).memory=s.memory ∧
    (branchReturned radix tag s).registers=s.registers ∧
    (branchReturned radix tag s).indices 3=tag ∧
    (∀ i, i≠3 → (branchReturned radix tag s).indices i=s.indices i) :=
  branchState_frames tag s

theorem branchReturned_small_pc (radix : ℕ) (s : MachineState) :
    (branchReturned radix 0 s).pc=address radix 2 := by
  simp [branchReturned]

theorem branchReturned_positive_pc (radix tag : ℕ) (s : MachineState) (hTag : 0 < tag) :
    (branchReturned radix tag s).pc=address radix 5 := by
  simp [branchReturned,hTag]

theorem classify_call (radix k g h : ℕ) (hgh : g ≤ h) (s : MachineState)
    (hpc : s.pc=address radix 1) (hK : s.indices 1=k)
    (hG : s.indices 4401=g) (hH : s.indices 4402=h) (hZero : s.indices 4609=0) :
    ∃ ticks tag, ticks ≤ 5 ∧
      execute (triageProgram radix) ticks s=some (branchReturned radix tag s) ∧
      ((tag=0 ∧ ticks=3 ∧ k < g) ∨
       (tag=1 ∧ ticks=5 ∧ g ≤ k ∧ k ≤ h) ∨
       (tag=2 ∧ ticks=5 ∧ h < k)) := by
  let source : MachineState := {s with pc:=0}
  obtain ⟨ticks,tag,hClock,hRun,hCases⟩ :=
    countBranchProgram_correct k g h hgh source rfl hK hG hH
  have hStart : relocateState (beforeBlocks radix 1).length source=s := by
    rw [beforeBlocks_length radix 1 (by decide)]
    change {s with pc:=address radix 1+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix 1) countBranchProgram
    (afterBlocks radix 1) (returnInstruction radix 1) ticks source (branchState tag source) hRun
  rw [←program_at_call radix 1 countBranchProgram (by decide) rfl,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix 1) countBranchProgram
    (afterBlocks radix 1) (returnInstruction radix 1) (branchState tag source)
    (branchState_halted tag source)
  rw [←program_at_call radix 1 countBranchProgram (by decide) rfl] at hFetch
  change (triageProgram radix)[(beforeBlocks radix 1).length+(branchState tag source).pc]?=
    some (returnInstruction radix 1) at hFetch
  change (triageProgram radix)[(beforeBlocks radix 1).length+5]?=
    some (returnInstruction radix 1) at hFetch
  have hReturn : execute (triageProgram radix) 1
      (relocateState (beforeBlocks radix 1).length (branchState tag source))=
      some (branchReturned radix tag s) := by
    simp [execute,step,hFetch,returnInstruction,branchReturned,branchState,relocateState,source,hZero]
  refine ⟨ticks+1,tag,by omega,?_,?_⟩
  · rw [execute_add,hTrace,Option.bind_some]
    exact hReturn
  · rcases hCases with hSmall|hBalanced|hLarge
    · exact Or.inl ⟨hSmall.1,by omega,hSmall.2.2⟩
    · exact Or.inr (Or.inl ⟨hBalanced.1,by omega,hBalanced.2.2⟩)
    · exact Or.inr (Or.inr ⟨hLarge.1,by omega,hLarge.2.2⟩)

theorem setup_call (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 3) :
    execute (triageProgram radix) 3 s=some (prepared radix s) := by
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments {s with pc:=0} rfl
  exact execute_call radix 3 (program setupAssignments) (by decide) (by decide) rfl s _ hpc 2 he hh

theorem prepared_memory_reals (radix : ℕ) (s : MachineState) :
    (prepared radix s).memory=s.memory ∧ (prepared radix s).registers=s.registers :=
  ⟨run_memory setupAssignments {s with pc:=0},run_reals setupAssignments {s with pc:=0}⟩

theorem prepared_values (radix g h : ℕ) (s : MachineState)
    (hG : s.indices 4401=g) (hH : s.indices 4402=h) (hZero : s.indices 4609=0) :
    (prepared radix s).pc=address radix 4 ∧
    (prepared radix s).indices 1=g ∧ (prepared radix s).indices 2=h := by
  simp [prepared,returned,setupAssignments,run,applyAssignment,destination,value,hG,hH,hZero]

theorem prepared_index_frame (radix : ℕ) (s : MachineState) (i : ℕ) (h1 : i≠1) (h2 : i≠2) :
    (prepared radix s).indices i=s.indices i := by
  simp [prepared,returned,setupAssignments,run,applyAssignment,destination,value,h1,h2]

end NLAAnnulusCountNormalizedControl
end

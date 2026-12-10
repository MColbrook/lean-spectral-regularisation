module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateDataWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData

theorem index_writes : programIndexWritesBelow tileProgram 13500 := by
  unfold programIndexWritesBelow
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow tileProgram 32 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execute_frames (ticks : ℕ) (s t : MachineState) (he : execute tileProgram ticks s=some t) :
    (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
    (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices tileProgram 13500 ticks s t index_writes he,
    NLARealRegisterFrames.execute_keeps_large_reals tileProgram 32 ticks s t real_writes he⟩

theorem setup_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute tileProgram 25 s=some t ∧ t.pc=address 1 ∧ Cached L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  have hInputs : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h15,h16,h17⟩
    exact ⟨h0,h1,h2,h3,h4,h15,h16,h17⟩
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,(execute_frames _ s _ hExec).1⟩
  exact cached_transfer L u _ (setup_cached L initial hInputs) (fun _ _ => rfl)

theorem assignments_execute (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b < 10)
    (hBlock : block b=call b next (program args))
    (hWrites : ∀ a∈args, destination a < 13400)
    (s : MachineState) (hpc : s.pc=address b) (hc : Cached L s) :
    ∃ t, execute tileProgram (args.length+1) s=some t ∧ t.pc=address next ∧ Cached L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  refine ⟨callResult b next u,execute_call b next _ hb hBlock s u hpc _ he hh,rfl,?_,
    run_memory args _,run_reals args _,rfl⟩
  apply cached_transfer L s _ hc
  intro i hi
  change (run args {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  have hw:=hWrites a ha
  omega

theorem alpha_execute (L : Layout) (s : MachineState) (hpc : s.pc=address 3) (hc : Cached L s) :
    ∃ t, execute tileProgram 3 s=some t ∧ t.pc=address 4 ∧ Cached L t ∧
      NLAToomWeightedAccumulate.inputValue t=1 ∧ t.memory=s.memory ∧ t.indices=s.indices ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u : MachineState := {s with pc:=2,registers:=Function.update (Function.update s.registers 8 1) 9 0}
  have he : execute alphaProgram 2 {s with pc:=0}=some u := by
    simp [alphaProgram,execute,step,u]
  have hh : Halted alphaProgram u := by simp [Halted,alphaProgram,u]
  have hExec := execute_call 3 4 alphaProgram (by decide) rfl s u hpc 2 he hh
  refine ⟨callResult 3 4 u,hExec,rfl,?_,?_,rfl,rfl,(execute_frames _ s _ hExec).2⟩
  · exact cached_transfer L s _ hc (fun _ _ => rfl)
  · apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue,callResult,relocateState,u]

end NLAPolynomialTileAccumulateControl

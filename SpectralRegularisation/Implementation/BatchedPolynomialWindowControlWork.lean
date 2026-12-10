module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowSetupWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowFramesWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowSetup NLABatchedPolynomialWindowFrames

theorem setup_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute panelProgram 35 s=some t ∧ t.pc=address 1 ∧ Cached L 0 0 0 t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hStart setupAssignments.length he hh
  have hInputInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h15,h16⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h15,h16⟩
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  · rcases setup_cached L initial hInputInitial with ⟨hparams,hptrs⟩
    rcases hptrs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine ⟨?_,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩
    rcases hparams with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩
  · exact (execute_frames (setupAssignments.length+1) s (callResult 0 1 u) hExec).1

theorem settings_execute (args : List Assignment) (b next : ℕ) (hb : b < 17)
    (hBlock : block b=call b next (NLANaturalIndexCode.program args))
    (hKeeps : ∀ a∈args, ¬paramSlot (destination a))
    (L : Layout) (s : MachineState) (hpc : s.pc=address b) (hp : Params L s) :
    ∃ t, execute panelProgram (args.length+1) s=some t ∧ t.pc=address next ∧
      Params L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices := by
  let u := run args {s with pc:=0}
  obtain ⟨he,hh,hpcU⟩ := program_correct args {s with pc:=0} rfl
  refine ⟨callResult b next u,execute_call b next _ hb hBlock s u hpc _ he hh,rfl,?_,
    run_memory args _,run_reals args _,rfl⟩
  apply params_transfer L s _ hp
  intro i hi
  change (run args {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  have hk := hKeeps a ha
  intro heq
  apply hk
  simpa only [←heq] using hi

end NLABatchedPolynomialWindowControl

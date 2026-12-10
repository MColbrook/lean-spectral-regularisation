module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinDataWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData

theorem index_writes : programIndexWritesBelow joinProgram 16700 := by
  unfold programIndexWritesBelow
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow joinProgram 32 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execute_frames (ticks : ℕ) (s t : MachineState) (he : execute joinProgram ticks s=some t) :
    (∀ i, 16700 ≤ i → t.indices i=s.indices i) ∧
    (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices joinProgram 16700 ticks s t index_writes he,
    NLARealRegisterFrames.execute_keeps_large_reals joinProgram 32 ticks s t real_writes he⟩

theorem setup_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute joinProgram 23 s=some t ∧ t.pc=address 1 ∧ Params L t ∧ OuterPointers L 0 t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,hp⟩:=program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec:=execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16⟩
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,(execute_frames _ s _ hExec).1⟩
  · exact params_transfer L u _ (setup_params L initial hiInitial) (fun _ _ => rfl)
  · have hp:=setup_outer L initial hiInitial
    exact ⟨hp.row_eq,hp.offset_eq,hp.source_eq⟩

theorem assignments_execute (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<13)
    (hBlock : block b=call b next (program args))
    (hKeeps : ∀ a∈args, ¬paramSlot (destination a))
    (s : MachineState) (hpc : s.pc=address b) (hc : Params L s) :
    ∃ t, execute joinProgram (args.length+1) s=some t ∧ t.pc=address next ∧ Params L t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  refine ⟨callResult b next u,execute_call b next _ hb hBlock s u hpc _ he hh,rfl,?_,
    run_memory args _,run_reals args _,rfl⟩
  apply params_transfer L s _ hc
  intro i hslot
  change (run args {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha heq
  apply hKeeps a ha
  simpa only [←heq] using hslot

theorem alpha_execute (L : Layout) (s : MachineState) (hpc : s.pc=address 1) (hc : Params L s) :
    ∃ t, execute joinProgram 3 s=some t ∧ t.pc=address 2 ∧ Params L t ∧
      NLAToomWeightedAccumulate.inputValue t=1 ∧ t.memory=s.memory ∧ t.indices=s.indices ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u : MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 8 1) 9 0}
  have he : execute alphaProgram 2 {s with pc:=0}=some u := by
    simp [alphaProgram,execute,step,u]
  have hh : Halted alphaProgram u := by simp [Halted,alphaProgram,u]
  have hExec:=execute_call 1 2 alphaProgram (by decide) rfl s u hpc 2 he hh
  refine ⟨callResult 1 2 u,hExec,rfl,params_transfer L s _ hc (fun _ _ => rfl),?_,rfl,rfl,
    (execute_frames _ s _ hExec).2⟩
  apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue,callResult,relocateState,u]

end NLABatchedPolynomialJoinControl


module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyProgramWork
public import SpectralRegularisation.Implementation.NaturalStackFramesWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel

structure Controls (N n w base stage cursor depth : ℕ) (s : MachineState) : Prop extends CoreInputs N n w base s where
  stage_eq : s.indices 6001=stage
  cursor_eq : s.indices 6005=cursor
  depth_eq : s.indices 6006=depth
  one : s.indices 6011=1

theorem Controls.transfer (N n w base stage cursor depth : ℕ) {s t : MachineState}
    (h : Controls N n w base stage cursor depth s)
    (hi : ∀ i, 6000 ≤ i → t.indices i=s.indices i) : Controls N n w base stage cursor depth t := by
  exact ⟨CoreInputs.transfer N n w base h.toCoreInputs (by intro i hlo hhi;exact hi i hlo),
    (hi 6001 (by decide)).trans h.stage_eq,(hi 6005 (by decide)).trans h.cursor_eq,
    (hi 6006 (by decide)).trans h.depth_eq,(hi 6011 (by decide)).trans h.one⟩

def pushArguments : List Assignment := [
  .literal 7 0,.add 5 6005 6010,.add 8 6000 6010,.add 9 6001 6010,.add 10 6002 6010]

def descentArguments : List Assignment := [
  .add 6005 5 6010,.add 6000 6002 6010,.add 6003 6046 6010,.add 6006 6006 6011,.add 6001 6010 6010]

def descentSources : List Program :=
  [program pushArguments,NLANaturalStackFrames.pushProgram 3,program descentArguments]

theorem push_arguments_values (N n w base stage cursor depth : ℕ) (s : MachineState)
    (h : Controls N n w base stage cursor depth s) :
    let ready := run pushArguments {s with pc:=0}
    ready.indices 5=cursor ∧ ready.indices 8=N ∧ ready.indices 9=stage ∧ ready.indices 10=n ∧
      Controls N n w base stage cursor depth ready ∧
      (∀ i, 6000 ≤ i → ready.indices i=s.indices i) := by
  have hi (i : ℕ) (hlo : 6000 ≤ i) : (run pushArguments {s with pc:=0}).indices i=s.indices i := by
    apply run_index_outside
    simp [pushArguments,destination]
    omega
  refine ⟨?_,?_,?_,?_,Controls.transfer N n w base stage cursor depth h hi,hi⟩
  all_goals simp [pushArguments,run,applyAssignment,value,destination,h.cursor_eq,h.dimension,h.stage_eq,h.half,h.zero]

theorem descent_arguments_values (N n w base stage cursor depth child : ℕ) (s : MachineState)
    (h : Controls N n w base stage cursor depth s) (hCursor : s.indices 5=cursor+3)
    (hChild : s.indices 6046=child) :
    Controls n n w child 0 (cursor+3) (depth+1) (run descentArguments {s with pc:=0}) := by
  constructor
  · constructor
    all_goals simp [descentArguments,run,applyAssignment,value,destination,h.half,h.width,h.zero,h.two,hChild]
  · simp [descentArguments,run,applyAssignment,value,destination,h.zero]
  · simp [descentArguments,run,applyAssignment,value,destination,h.zero,hCursor]
  · simp [descentArguments,run,applyAssignment,value,destination,h.depth_eq,h.one]
  · simp [descentArguments,run,applyAssignment,value,destination,h.one]

/-- The relative three-field frame is materialized before changing the active
node. Both field stores and every setup/descent instruction are charged. -/
theorem descent_trace (N n w base stage cursor depth : ℕ) (s : MachineState)
    (h : Controls N n w base stage cursor depth s) (hCache : CacheValues N n w base s) :
    ∃ final, ChainExecution descentSources s 23 final ∧
      Controls n n w (NLAStructuredInverseDFSLayout.childBase N n w base) 0 (cursor+3) (depth+1) final ∧
      (∀ i < 3, final.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ)) ∧
      (∀ x, x < cursor ∨ cursor+3 ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i=s.registers i) := by
  let ready := run pushArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct pushArguments {s with pc:=0} rfl
  obtain ⟨hCursor,hN,hStage,hn,hReady,hiReady⟩ := push_arguments_values N n w base stage cursor depth s h
  obtain ⟨pushed,hePush,hhPush,hpPush,hCursorPush,hWords,hmPush,hiPush,hrPush⟩ :=
    NLANaturalStackFrames.pushProgram_correct 3 cursor {ready with pc:=0} rfl hCursor
  have hPushed : Controls N n w base stage cursor depth pushed :=
    Controls.transfer N n w base stage cursor depth hReady (by intro i hlo;exact hiPush i (by omega) (by omega))
  have hChild : pushed.indices 6046=NLAStructuredInverseDFSLayout.childBase N n w base := by
    rw [hiPush 6046 (by decide) (by decide),hiReady 6046 (by decide)]
    exact hCache (6046,NLAStructuredInverseDFSLayout.childBase N n w base) (by simp [cachePairs])
  let final := run descentArguments {pushed with pc:=0}
  obtain ⟨heDescent,hhDescent,hpDescent⟩ := program_correct descentArguments {pushed with pc:=0} rfl
  have hControls := descent_arguments_values N n w base stage cursor depth
    (NLAStructuredInverseDFSLayout.childBase N n w base) pushed hPushed hCursorPush hChild
  have hTail := ChainExecution.cons (program descentArguments) [] pushed final final 5 0 heDescent hhDescent (ChainExecution.nil final)
  have hMiddle := ChainExecution.cons (NLANaturalStackFrames.pushProgram 3) _ ready pushed final 10 _ hePush hhPush hTail
  have hTrace := ChainExecution.cons (program pushArguments) _ s ready final 5 _ heArgs hhArgs hMiddle
  refine ⟨final,hTrace,hControls,?_,?_,?_,?_⟩
  · intro i hi
    rw [show final.memory=pushed.memory from run_memory _ _]
    rw [hWords i hi]
    interval_cases i
    · exact congrArg (fun x : ℕ => (x : ℝ)) hN
    · exact congrArg (fun x : ℕ => (x : ℝ)) hStage
    · exact congrArg (fun x : ℕ => (x : ℝ)) hn
  · intro x hx
    rw [show final.memory=pushed.memory from run_memory _ _]
    exact (hmPush x hx).trans (congrFun (run_memory pushArguments {s with pc:=0}) x)
  · intro i hlo
    apply (run_index_outside descentArguments {pushed with pc:=0} i ?_).trans
    exact (hiPush i (by omega) (by omega)).trans (hiReady i (by omega))
    simp [descentArguments,destination]
    omega
  · intro i hlo
    exact (congrFun (run_reals descentArguments {pushed with pc:=0}) i).trans
      ((hrPush i (by omega)).trans (congrFun (run_reals pushArguments {s with pc:=0}) i))

end NLAStructuredInverseDFSDescent

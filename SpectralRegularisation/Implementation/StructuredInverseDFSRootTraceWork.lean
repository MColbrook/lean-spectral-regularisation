module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRootProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRootTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSHalf
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSBasicCalls NLAStructuredInverseDFSGuards
  NLAStructuredInverseDFSSubtreeModel NLAStructuredInverseDFSClockExecution
  NLAStructuredInverseDFSRootProgram

theorem root_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (w level base cursor : ℕ) (hw : 1 ≤ w) (s : MachineState)
    (h : Inputs (2^level) w base cursor s) (hInput : NodeInput (2^level) w base s.memory)
    (hStack : cursor+3*level ≤ base) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ rootClock q R level w ∧
      readRect final.memory base (2^level) (2^level)*readRect s.memory base (2^level) (2^level)=1 ∧
      readRect s.memory base (2^level) (2^level)*readRect final.memory base (2^level) (2^level)=1 ∧
      (∃ stop, inputEnd (2^level) w base ≤ stop ∧
        ∀ x, (x < base ∨ stop ≤ x) → (x < cursor ∨ cursor+3*level ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let ready := run setupArguments {s with pc:=0}
  obtain ⟨heSetup,hhSetup,hpSetup⟩ := program_correct setupArguments {s with pc:=0} rfl
  have hEntry := setup_entry (2^level) w base cursor s h
  have hEntrySource : EntryInputs (2^level) w base cursor 0 {ready with pc:=0} :=
    EntryInputs.transfer_core (2^level) w base cursor 0 hEntry (by intros;rfl)
  have hmReady : ready.memory=s.memory := run_memory setupArguments _
  have hInputReady : NodeInput (2^level) w base ready.memory := by rw [hmReady];exact hInput
  obtain ⟨ticks,subtree,heSub,hSub,htSub⟩ :=
    subtree_clock_execute scheme hq w hw level base cursor 0 {ready with pc:=0} rfl hEntrySource hInputReady hStack
  let final : MachineState := {subtree with pc:=address scheme 8}
  have heGuard : execute (controller scheme) 1 subtree=some final := by
    simpa using return_guard_execute scheme 0 subtree hSub.pc_eq hSub.entry.depth_eq hSub.entry.zero
  have heNode : execute (controller scheme) (ticks+1) {ready with pc:=0}=some final := by
    rw [execute_add,heSub];exact heGuard
  have hhNode : Halted (controller scheme) final := controller_halted scheme final rfl
  have hTail := ChainExecution.cons (controller scheme) [] ready final final (ticks+1) 0 heNode hhNode (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program setupArguments) [controller scheme] s ready final 9 _ heSetup hhSetup hTail
  refine ⟨ticks+12,final,?_,?_,?_,?_,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · dsimp only [rootClock];omega
  · have hh := hSub.left_inverse
    rw [hmReady] at hh
    exact hh
  · have hh := hSub.right_inverse
    rw [hmReady] at hh
    exact hh
  · obtain ⟨stop,hStop,hm⟩ := hSub.finite_frame
    refine ⟨stop,hStop,?_⟩
    intro x hx hs
    exact (hm x hx hs).trans (congrFun hmReady x)
  · intro i hi
    exact (hSub.indices i hi).trans (setup_index_frame s i hi)
  · intro i hi
    exact (hSub.registers i hi).trans (congrFun (run_reals setupArguments {s with pc:=0}) i)

end NLAStructuredInverseDFSRootTrace


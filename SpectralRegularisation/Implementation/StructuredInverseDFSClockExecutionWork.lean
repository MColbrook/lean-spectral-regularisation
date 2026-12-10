module

public import SpectralRegularisation.Implementation.StructuredInverseDFSInternalClockWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSClockExecution
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSHalf
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSBasicCalls NLAStructuredInverseDFSGuards
  NLAStructuredInverseDFSSubtreeModel NLAStructuredInverseDFSResume NLAStructuredInverseDFSInternalClock
  NLAStructuredInverseDFSClock NLAStructuredInverseDFSExecution

theorem leaf_subtree_clock_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N w base cursor depth level : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (h : EntryInputs N w base cursor depth s) (hInput : NodeInput N w base s.memory)
    (hCut : ¬2*w<N) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme N w base cursor depth level s final ∧ ticks ≤ 2+NLAStructuredInverseDFSLeaf.leafClock q R N := by
  let ready : MachineState := {s with pc:=address scheme 1,indices:=Function.update s.indices 6053 (2*w)}
  have heGuard : execute (controller scheme) 2 s=some ready := by
    simpa only [ite_eq_right hCut] using entry_guard_execute scheme N w s hpc h.dimension h.width h.two
  have hReady : EntryInputs N w base cursor depth ready :=
    EntryInputs.transfer_core N w base cursor depth h (by
      intro i hlo hhi
      exact Function.update_of_ne (by omega) _ _)
  obtain ⟨ticks,final,heLeaf,hpcFinal,htLeaf,hLeft,hRight,hEntry,hm,hi,hr⟩ :=
    leaf_execute scheme hq N w base cursor depth ready rfl hReady hInput
  have heAll : execute (controller scheme) (2+ticks) s=some final := by
    rw [execute_add,heGuard];exact heLeaf
  refine ⟨2+ticks,final,heAll,subtree_result_of_low_frame scheme N w base cursor depth level (2+ticks)
    s final heAll hpcFinal hLeft hRight hEntry ?_ ?_ ?_,by omega⟩
  · intro x hx hs;exact hm x (Or.inl hx)
  · intro i hlo
    exact (hi i hlo).trans (Function.update_of_ne (by omega) _ _)
  · intro i hlo;exact hr i (by omega)

theorem internal_entry_clock_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w level budget : ℕ) (hn : 1 ≤ n)
    (ih : ∀ (base cursor depth : ℕ) (s : MachineState), s.pc=address scheme 0 →
      EntryInputs n w base cursor depth s → NodeInput n w base s.memory → cursor+3*level ≤ base →
      ∃ ticks final, execute (controller scheme) ticks s=some final ∧
        SubtreeResult scheme n w base cursor depth level s final ∧ ticks ≤ budget)
    (base cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3*(level+1) ≤ base) (hCut : 2*w<n+n) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme (n+n) w base cursor depth (level+1) s final ∧ ticks ≤ 2+2*budget+bodyClock q R n w 0 := by
  let ready : MachineState := {s with pc:=address scheme 2,indices:=Function.update s.indices 6053 (2*w)}
  have heGuard : execute (controller scheme) 2 s=some ready := by
    simpa only [ite_eq_left hCut] using entry_guard_execute scheme (n+n) w s hpc h.dimension h.width h.two
  have hReady : EntryInputs (n+n) w base cursor depth ready :=
    EntryInputs.transfer_core (n+n) w base cursor depth h (by
      intro i hlo hhi
      exact Function.update_of_ne (by omega) _ _)
  obtain ⟨ticks,final,he,hResult,ht⟩ := internal_execute_clock scheme hq n w level budget hn ih base cursor depth ready rfl hReady hInput hStack
  have heAll : execute (controller scheme) (2+ticks) s=some final := by
    rw [execute_add,heGuard];exact he
  rw [bodyClock_base_eq q R n w base] at ht
  refine ⟨2+ticks,final,heAll,SubtreeResult.before_memory_eq scheme (n+n) w base cursor depth (level+1)
    s ready final hResult rfl (by intro i hlo;exact Function.update_of_ne (by omega) _ _) (by intros;rfl),by omega⟩

/-- ONE fixed controller actually inverts the ordinary canonical input at every
dyadic order, with the child inputs and both child executions constructed by
level induction. No successful trace, child inverse, pivot or rank oracle is an
input. Its actual counted execution is bounded by the explicit charged recurrence. -/
theorem subtree_clock_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (w : ℕ) (hw : 1 ≤ w) (level base cursor depth : ℕ) (s : MachineState)
    (hpc : s.pc=address scheme 0) (h : EntryInputs (2^level) w base cursor depth s)
    (hInput : NodeInput (2^level) w base s.memory) (hStack : cursor+3*level ≤ base) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme (2^level) w base cursor depth level s final ∧ ticks ≤ treeClock q R level w := by
  induction level generalizing base cursor depth s with
  | zero =>
    exact leaf_subtree_clock_execute scheme hq 1 w base cursor depth 0 s hpc h hInput (by omega)
  | succ level ih =>
    by_cases hCut : 2*w<2^(level+1)
    · have hn : 1 ≤ 2^level := by have hp : 0<2^level := pow_pos (by decide) _;omega
      have hSize : 2^(level+1)=2^level+2^level := by rw [pow_succ];omega
      rw [treeClock,if_pos hCut,hSize]
      rw [hSize] at h hInput hCut
      exact internal_entry_clock_execute scheme hq (2^level) w level (treeClock q R level w) hn ih base cursor depth s hpc h hInput hStack hCut
    · rw [treeClock,if_neg hCut]
      exact leaf_subtree_clock_execute scheme hq (2^(level+1)) w base cursor depth (level+1) s hpc h hInput hCut

end NLAStructuredInverseDFSClockExecution


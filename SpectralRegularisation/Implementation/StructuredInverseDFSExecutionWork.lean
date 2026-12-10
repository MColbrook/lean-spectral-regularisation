module

public import SpectralRegularisation.Implementation.StructuredInverseDFSInternalWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSExecution
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSHalf
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSBasicCalls NLAStructuredInverseDFSGuards
  NLAStructuredInverseDFSSubtreeModel NLAStructuredInverseDFSResume NLAStructuredInverseDFSInternal

theorem SubtreeResult.before_memory_eq {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N w base cursor depth level : ℕ) (s ready final : MachineState)
    (h : SubtreeResult scheme N w base cursor depth level ready final)
    (hm : ready.memory=s.memory)
    (hi : ∀ i, 6100 ≤ i → ready.indices i=s.indices i)
    (hr : ∀ i, 10 ≤ i → ready.registers i=s.registers i) :
    SubtreeResult scheme N w base cursor depth level s final := by
  refine ⟨h.pc_eq,?_,?_,h.entry,?_,?_,?_⟩
  · rw [←hm];exact h.left_inverse
  · rw [←hm];exact h.right_inverse
  · obtain ⟨stop,hStop,hMemory⟩ := h.finite_frame
    exact ⟨stop,hStop,by intro x hx hs;exact (hMemory x hx hs).trans (congrFun hm x)⟩
  · intro i hlo;exact (h.indices i hlo).trans (hi i hlo)
  · intro i hlo;exact (h.registers i hlo).trans (hr i hlo)

theorem leaf_subtree_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N w base cursor depth level : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (h : EntryInputs N w base cursor depth s) (hInput : NodeInput N w base s.memory)
    (hCut : ¬2*w<N) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme N w base cursor depth level s final := by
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
    s final heAll hpcFinal hLeft hRight hEntry ?_ ?_ ?_⟩
  · intro x hx hs;exact hm x (Or.inl hx)
  · intro i hlo
    exact (hi i hlo).trans (Function.update_of_ne (by omega) _ _)
  · intro i hlo;exact hr i (by omega)

theorem internal_entry_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w level : ℕ) (hn : 1 ≤ n)
    (ih : ∀ (base cursor depth : ℕ) (s : MachineState), s.pc=address scheme 0 →
      EntryInputs n w base cursor depth s → NodeInput n w base s.memory → cursor+3*level ≤ base →
      ∃ ticks final, execute (controller scheme) ticks s=some final ∧
        SubtreeResult scheme n w base cursor depth level s final)
    (base cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3*(level+1) ≤ base) (hCut : 2*w<n+n) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme (n+n) w base cursor depth (level+1) s final := by
  let ready : MachineState := {s with pc:=address scheme 2,indices:=Function.update s.indices 6053 (2*w)}
  have heGuard : execute (controller scheme) 2 s=some ready := by
    simpa only [ite_eq_left hCut] using entry_guard_execute scheme (n+n) w s hpc h.dimension h.width h.two
  have hReady : EntryInputs (n+n) w base cursor depth ready :=
    EntryInputs.transfer_core (n+n) w base cursor depth h (by
      intro i hlo hhi
      exact Function.update_of_ne (by omega) _ _)
  obtain ⟨ticks,final,he,hResult⟩ := internal_execute scheme hq n w level hn ih base cursor depth ready rfl hReady hInput hStack
  have heAll : execute (controller scheme) (2+ticks) s=some final := by
    rw [execute_add,heGuard];exact he
  exact ⟨2+ticks,final,heAll,SubtreeResult.before_memory_eq scheme (n+n) w base cursor depth (level+1)
    s ready final hResult rfl (by intro i hlo;exact Function.update_of_ne (by omega) _ _) (by intros;rfl)⟩

/-- ONE fixed controller actually inverts the ordinary canonical input at every
dyadic order, with the child inputs and both child executions constructed by
level induction. No successful trace, child inverse, pivot or rank oracle is an
input. This theorem is semantic; its quantitative clock bound is separate. -/
theorem subtree_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (w : ℕ) (hw : 1 ≤ w) (level base cursor depth : ℕ) (s : MachineState)
    (hpc : s.pc=address scheme 0) (h : EntryInputs (2^level) w base cursor depth s)
    (hInput : NodeInput (2^level) w base s.memory) (hStack : cursor+3*level ≤ base) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧
      SubtreeResult scheme (2^level) w base cursor depth level s final := by
  induction level generalizing base cursor depth s with
  | zero =>
    exact leaf_subtree_execute scheme hq 1 w base cursor depth 0 s hpc h hInput (by omega)
  | succ level ih =>
    by_cases hCut : 2*w<2^(level+1)
    · have hn : 1 ≤ 2^level := by have hp : 0<2^level := pow_pos (by decide) _;omega
      have hSize : 2^(level+1)=2^level+2^level := by rw [pow_succ];omega
      rw [hSize] at h hInput hCut ⊢
      exact internal_entry_execute scheme hq (2^level) w level hn ih base cursor depth s hpc h hInput hStack hCut
    · exact leaf_subtree_execute scheme hq (2^(level+1)) w base cursor depth (level+1) s hpc h hInput hCut

end NLAStructuredInverseDFSExecution


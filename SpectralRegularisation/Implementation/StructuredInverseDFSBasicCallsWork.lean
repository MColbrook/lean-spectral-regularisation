module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGuardsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSBasicCalls
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSControlStructure
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSLeaf
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram
  NLAStructuredInverseDFSPreparedNode NLAStructuredInverseDFSFirstPrefix
  NLAStructuredInverseDFSFirstDescent NLAStructuredInverseDFSReturnProgram NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSDescent

theorem EntryInputs.transfer_core (N w base cursor depth : ℕ) {s t : MachineState}
    (h : EntryInputs N w base cursor depth s)
    (hi : ∀ i, 6000 ≤ i → i ≤ 6012 → t.indices i=s.indices i) : EntryInputs N w base cursor depth t :=
  ⟨(hi 6000 (by decide) (by decide)).trans h.dimension,(hi 6004 (by decide) (by decide)).trans h.width,
    (hi 6003 (by decide) (by decide)).trans h.base_eq,(hi 6005 (by decide) (by decide)).trans h.cursor_eq,
    (hi 6006 (by decide) (by decide)).trans h.depth_eq,(hi 6001 (by decide) (by decide)).trans h.stage_eq,
    (hi 6010 (by decide) (by decide)).trans h.zero,(hi 6011 (by decide) (by decide)).trans h.one,
    (hi 6012 (by decide) (by decide)).trans h.two⟩

theorem leaf_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N w base cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 1)
    (h : EntryInputs N w base cursor depth s) (hInput : NodeInput N w base s.memory) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧ final.pc=address scheme 3 ∧
      ticks ≤ leafClock q R N ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory base N*NLAMatrixMemoryRefinement.readMatrix s.memory base N=1 ∧
      NLAMatrixMemoryRefinement.readMatrix s.memory base N*NLAMatrixMemoryRefinement.readMatrix final.memory base N=1 ∧
      EntryInputs N w base cursor depth final ∧
      (∀ x, x < base ∨ leafEnd q R N base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hEntry,hm,hi,hr⟩ := leaf_trace scheme hq N w base cursor depth s h hInput
  have he := controller_chain_execute scheme 1 (address scheme 3) (leafSources scheme) (by decide)
    (by simp [leafSources]) rfl s result ticks hpc hTrace
  exact ⟨ticks,{result with pc:=address scheme 3},he,rfl,ht,hLeft,hRight,
    ⟨hEntry.dimension,hEntry.width,hEntry.base_eq,hEntry.cursor_eq,hEntry.depth_eq,hEntry.stage_eq,hEntry.zero,hEntry.one,hEntry.two⟩,
    hm,hi,hr⟩

theorem first_descent_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w base cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 2)
    (h : EntryInputs (n+n) w base cursor depth s) (hInput : NodeInput (n+n) w base s.memory)
    (hStack : cursor+3 ≤ base) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧ final.pc=address scheme 0 ∧
      ticks ≤ firstPrefixClock n w+3*n+35 ∧
      EntryInputs n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) (cursor+3) (depth+1) final ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) final.memory ∧
      Gathered n w base s.memory final.memory ∧
      (∀ i < 3, final.memory (cursor+i)=([n+n,1,n].getD i 0 : ℝ)) ∧
      (∀ x, (x < inputEnd (n+n) w base ∨
        inputEnd n w (NLAStructuredInverseDFSLayout.childBase (n+n) n w base) ≤ x) →
        (x < cursor ∨ cursor+3 ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hEntry,hChild,hG,hWords,hm,hi,hr⟩ := first_descent_trace n w base cursor depth s h hInput hStack
  have he := controller_chain_execute scheme 2 (address scheme 0) firstDescentSources (by decide)
    (by simp [firstDescentSources,NLAStructuredInverseDFSHalf.halfSources]) rfl s result ticks hpc hTrace
  exact ⟨ticks,{result with pc:=address scheme 0},he,rfl,ht,
    ⟨hEntry.dimension,hEntry.width,hEntry.base_eq,hEntry.cursor_eq,hEntry.depth_eq,hEntry.stage_eq,hEntry.zero,hEntry.one,hEntry.two⟩,
    hChild,hG,hWords,hm,hi,hr⟩

theorem return_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N n w base stage cursor depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 4)
    (h : ReturnInputs w (NLAStructuredInverseDFSLayout.childBase N n w base) cursor depth s)
    (hWords : ∀ i < 3, s.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ)) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧ final.pc=address scheme 5 ∧
      ticks ≤ 11*NLANaturalStackFrames.decodeWork [N,stage,n]+131 ∧
      Controls N n w base stage cursor depth final ∧ CacheValues N n w base final ∧
      final.indices 6007=NLAStructuredInverseDFSLayout.childBase N n w base ∧ final.memory=s.memory ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hControls,hCache,hChild,hm,hi,hr⟩ := return_trace N n w base stage cursor depth s h hWords
  have he := controller_chain_execute scheme 4 (address scheme 5) returnSources (by decide)
    (by simp [returnSources]) rfl s result ticks hpc hTrace
  exact ⟨ticks,{result with pc:=address scheme 5},he,rfl,ht,
    ⟨⟨hControls.dimension,hControls.half,hControls.width,hControls.base_eq,hControls.zero,hControls.two⟩,
      hControls.stage_eq,hControls.cursor_eq,hControls.depth_eq,hControls.one⟩,
    hCache,hChild,hm,hi,hr⟩

end NLAStructuredInverseDFSBasicCalls

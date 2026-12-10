module

public import SpectralRegularisation.Implementation.PositiveInverseOperationsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAMatrixMemoryRefinement

theorem child_input_trace (q R n d stage base stack depth source : ℕ) (hD : d ≤ n) (hSource : source ≤ 26)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (copyChildInputSources q R source) s ticks final ∧
      ticks ≤ 50*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (childBase q R base n) d = readMatrix s.memory (slot base n source) d ∧
      (∀ a, a < childBase q R base n ∨ childBase q R base n+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let assignments := dimensionAssignments false++slotAssignments 16 source++childPointerAssignments q R 17
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = d ∧ arguments.indices 20 = d ∧
      arguments.indices 16 = slot base n source ∧ arguments.indices 17 = childBase q R base n := by
    simp [arguments,assignments,dimensionAssignments,slotAssignments,childPointerAssignments,
      run,applyAssignment,value,destination,h.child,h.zero,h.base,h.square,slot,NLAPositiveInverseLayout.childBase,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,dimensionAssignments,slotAssignments,childPointerAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  have hBefore : slot base n source+2*d*d ≤ childBase q R base n :=
    (source_slot_before_product base n d source hD hSource).trans
      ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := gather_block_correct d d (slot base n source) 0 0 (childBase q R base n)
    {arguments with pc := 0} (by omega) (Or.inr (by simpa using hBefore)) rfl hValues.1 hValues.2.1
      (by simpa using hValues.2.2.1) hValues.2.2.2
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 9 _ heArgs hhArgs hTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i hI hScratch)
  refine ⟨t+11,final,?_,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [copyChildInputSources,show 9+1+(t+1+0) = t+11 by omega] using hTrace
  · have hSquare := Nat.mul_self_le_mul_self hD
    nlinarith only [ht,hSquare]
  · rw [hMemory] at hw
    rw [hw]
    ext i j
    simp [NLAMatrixMemoryRefinement.readBlock,NLAMatrixMemoryRefinement.readMatrix]
  · intro a ha
    exact (hm a ha).trans (congrFun hMemory a)
  · intro i hI
    exact (hr i hI).trans (congrFun hRegisters i)

theorem push_descend {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (s : MachineState)
    (hpc : s.pc = address scheme 4) (h : Controls n d stage base stack depth s) :
    ∃ final, execute (inverseProgram scheme) 25 s = some final ∧ final.pc = 0 ∧
      final.indices 1100 = d ∧ final.indices 1200 = childBase q R base n ∧
      final.indices 1201 = stack+3 ∧ final.indices 1202 = depth+1 ∧
      (∀ i < 3, final.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ)) ∧
      (∀ a, a < stack ∨ stack+3 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let prepared := run [.add 5 1201 1110] {s with pc := 0}
  obtain ⟨hePrep,hhPrep,hpPrep⟩ := program_correct [.add 5 1201 1110] {s with pc := 0} rfl
  have hPreparedPointer : prepared.indices 5 = stack := by
    simp [prepared,run,applyAssignment,value,destination,h.cursor,h.zero]
  have prepIndex (i : ℕ) (hi : 1063 ≤ i) : prepared.indices i = s.indices i := by
    apply run_index_outside
    simp [destination]
    omega
  have hPrepControls := h.transfer (by intro i hi hScratch;exact prepIndex i hi)
  obtain ⟨marshaled,heMarshal,hhMarshal,hpMarshal,hMarshalValues,hMarshalIndex,hMarshalMemory,hMarshalReal⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_correct 3 1100 8 {prepared with pc := 0}
      (by decide) (by decide) (Or.inl (by decide)) rfl
  have marshalIndex (i : ℕ) (hi : 1063 ≤ i) : marshaled.indices i = s.indices i :=
    (hMarshalIndex i (Or.inr (by omega)) (by omega)).trans (prepIndex i hi)
  have hMarshalControls := h.transfer (by intro i hi hScratch;exact marshalIndex i hi)
  have hMarshalPointer : marshaled.indices 5 = stack :=
    (hMarshalIndex 5 (Or.inl (by decide)) (by decide)).trans hPreparedPointer
  obtain ⟨pushed,hePush,hhPush,hpPush,hPointer,hWords,hMemory,hIndex,hReal⟩ :=
    NLANaturalStackFrames.pushProgram_correct 3 stack {marshaled with pc := 0} rfl hMarshalPointer
  have pushedIndex (i : ℕ) (hi : 1063 ≤ i) : pushed.indices i = s.indices i :=
    (hIndex i (by omega) (by omega)).trans (marshalIndex i hi)
  have hPushed := h.transfer (by intro i hi hScratch;exact pushedIndex i hi)
  have savedWord (i : ℕ) (hi : i < 3) : pushed.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ) := by
    have hw := hWords i hi
    rw [hMarshalValues i hi] at hw
    interval_cases i <;>
      simpa [hPrepControls.dimension,hPrepControls.stage,hPrepControls.child] using hw
  let result := run (activateAssignments q R) {pushed with pc := 0}
  obtain ⟨heActivate,hhActivate,hpActivate⟩ := program_correct (activateAssignments q R) {pushed with pc := 0} rfl
  have hValues : result.indices 1100 = d ∧ result.indices 1200 = childBase q R base n ∧
      result.indices 1201 = stack+3 ∧ result.indices 1202 = depth+1 := by
    simp [result,activateAssignments,childPointerAssignments,run,applyAssignment,value,destination,
      hPushed.child,hPushed.base,hPushed.square,hPushed.depth,hPushed.zero,hPushed.one,hPointer,
      NLAPositiveInverseLayout.childBase,Nat.mul_assoc]
  have hTail := ChainExecution.cons (program (activateAssignments q R)) [] pushed result result
    6 0 heActivate hhActivate (ChainExecution.nil result)
  have hPushTail := ChainExecution.cons (NLANaturalStackFrames.pushProgram 3) _ marshaled pushed result
    10 _ hePush hhPush hTail
  have hMarshalTail := ChainExecution.cons (NLANaturalFrameMarshalling.metadataCopyProgram 3 1100 8) _
    prepared marshaled result 4 _ heMarshal hhMarshal hPushTail
  have hTrace := ChainExecution.cons (program [.add 5 1201 1110]) _ s prepared result
    1 _ hePrep hhPrep hMarshalTail
  have hAll : ChainExecution (sources scheme 4) s 25 result := hTrace
  have he := execute_sources scheme 4 25 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources,pushSources]) s result hpc hAll
  let final : MachineState := {result with pc := 0}
  refine ⟨final,he,rfl,hValues.1,hValues.2.1,hValues.2.2.1,hValues.2.2.2,?_,?_,?_,?_⟩
  · intro i hi
    change (run (activateAssignments q R) {pushed with pc := 0}).memory (stack+i) = _
    rw [run_memory]
    exact savedWord i hi
  · intro a ha
    change (run (activateAssignments q R) {pushed with pc := 0}).memory a = _
    rw [run_memory,hMemory a ha,hMarshalMemory]
    exact congrFun (run_memory [.add 5 1201 1110] {s with pc := 0}) a
  · intro i hi
    have hActivate : result.indices i = pushed.indices i := by
      apply run_index_outside
      simp [activateAssignments,childPointerAssignments,destination]
      omega
    exact hActivate.trans (pushedIndex i (by omega))
  · intro i hi
    change (run (activateAssignments q R) {pushed with pc := 0}).registers i = _
    rw [run_reals,hReal i (by omega),hMarshalReal]
    exact congrFun (run_reals [.add 5 1201 1110] {s with pc := 0}) i

end NLAPositiveInverseCalls

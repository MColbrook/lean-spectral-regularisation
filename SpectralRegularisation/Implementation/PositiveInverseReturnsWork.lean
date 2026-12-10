module

public import SpectralRegularisation.Implementation.PositiveInverseCallsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseReturns
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations

/-- The return path decodes only the relative parent order, stage and child
order. The child output address is captured as a natural index before decoding. -/
theorem pop_trace (q R n d stage base stack depth : ℕ) (s : MachineState)
    (hN : s.indices 1100 = d) (hBase : s.indices 1200 = childBase q R base n)
    (hCursor : s.indices 1201 = stack+3) (hDepth : s.indices 1202 = depth+1)
    (hZero : s.indices 1110 = 0) (hOne : s.indices 1111 = 1) (hTwo : s.indices 1112 = 2)
    (hWords : ∀ i < 3, s.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ)) :
    ∃ ticks final, ChainExecution (popSources q R) s ticks final ∧
      ticks ≤ 11*NLANaturalStackFrames.decodeWork [n,stage,d]+58 ∧
      Controls n d stage base stack depth final ∧
      final.indices 1203 = childBase q R base n+2*d*d ∧ final.memory = s.memory ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  let captured := run captureAssignments {s with pc := 0}
  obtain ⟨heCapture,hhCapture,hpCapture⟩ := program_correct captureAssignments {s with pc := 0} rfl
  have hCapturedPointer : captured.indices 5 = stack+3 := by
    simp [captured,captureAssignments,run,applyAssignment,value,destination,hCursor,hZero]
  have hCapturedOutput : captured.indices 1203 = childBase q R base n+2*d*d := by
    simp [captured,captureAssignments,run,applyAssignment,value,destination,hN,hBase,hTwo]
    ring
  have captureIndex (i : ℕ) (hi : i ∉ [5,1070,1072,1203]) : captured.indices i = s.indices i := by
    apply run_index_outside
    simp_all [captureAssignments,destination]
  have hCaptureMemory : captured.memory = s.memory := run_memory _ _
  have hCaptureReal : captured.registers = s.registers := run_reals _ _
  obtain ⟨t,popped,hePop,hhPop,htPop,hpPop,hPopPointer,hPopMemory,hPopValues,hPopIndex,hPopReal⟩ :=
    NLANaturalStackFrames.popProgram_correct 3 stack [n,stage,d] {captured with pc := 0}
      rfl rfl hCapturedPointer (by intro i hi;simpa only [hCaptureMemory] using hWords i hi)
  obtain ⟨marshaled,heMarshal,hhMarshal,hpMarshal,hMarshalValues,hMarshalIndex,hMarshalMemory,hMarshalReal⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_correct 3 8 1100 {popped with pc := 0}
      (by decide) (by decide) (Or.inr (by decide)) rfl
  have parentValue (i : ℕ) (hi : i < 3) : marshaled.indices (1100+i) = [n,stage,d].getD i 0 := by
    rw [hMarshalValues i hi]
    exact hPopValues i hi
  have hn : marshaled.indices 1100 = n := by simpa using parentValue 0 (by decide)
  have hs : marshaled.indices 1101 = stage := by simpa using parentValue 1 (by decide)
  have hd : marshaled.indices 1102 = d := by simpa using parentValue 2 (by decide)
  have marshaledIndex (i : ℕ) (hi : i ∉ [5,1070,1072,1100,1101,1102,1203]) (hLow : 11 ≤ i) :
      marshaled.indices i = s.indices i := by
    rw [hMarshalIndex i (by simp_all;omega) (by omega)]
    exact (hPopIndex i hLow).trans (captureIndex i (by simp_all))
  have hPointer : marshaled.indices 5 = stack :=
    (hMarshalIndex 5 (Or.inl (by decide)) (by decide)).trans hPopPointer
  have hOutput : marshaled.indices 1203 = childBase q R base n+2*d*d :=
    (hMarshalIndex 1203 (Or.inr (by decide)) (by decide)).trans
      ((hPopIndex 1203 (by decide)).trans hCapturedOutput)
  have hb : marshaled.indices 1200 = childBase q R base n :=
    (marshaledIndex 1200 (by decide) (by decide)).trans hBase
  have hdep : marshaled.indices 1202 = depth+1 :=
    (marshaledIndex 1202 (by decide) (by decide)).trans hDepth
  have hz : marshaled.indices 1110 = 0 :=
    (marshaledIndex 1110 (by decide) (by decide)).trans hZero
  have ho : marshaled.indices 1111 = 1 :=
    (marshaledIndex 1111 (by decide) (by decide)).trans hOne
  have ht : marshaled.indices 1112 = 2 :=
    (marshaledIndex 1112 (by decide) (by decide)).trans hTwo
  let result := run (restoreAssignments q R) {marshaled with pc := 0}
  obtain ⟨heRestore,hhRestore,hpRestore⟩ := program_correct (restoreAssignments q R) {marshaled with pc := 0} rfl
  have hResult : Controls n d stage base stack depth result := by
    constructor <;>
      simp [result,restoreAssignments,run,applyAssignment,value,destination,hn,hd,hs,hb,hdep,hz,ho,ht,
        hPointer,NLAPositiveInverseLayout.childBase,Nat.mul_assoc]
  have hResultOutput : result.indices 1203 = childBase q R base n+2*d*d := by
    have hFrame : result.indices 1203 = marshaled.indices 1203 := by
      apply run_index_outside
      simp [restoreAssignments,destination]
    exact hFrame.trans hOutput
  have hTail := ChainExecution.cons (program (restoreAssignments q R)) [] marshaled result result
    6 0 heRestore hhRestore (ChainExecution.nil result)
  have hMarshalTail := ChainExecution.cons (NLANaturalFrameMarshalling.metadataCopyProgram 3 8 1100) _
    popped marshaled result 4 _ heMarshal hhMarshal hTail
  have hPopTail := ChainExecution.cons (NLANaturalStackFrames.popProgram 3) _ captured popped result
    t _ hePop hhPop hMarshalTail
  have hTrace := ChainExecution.cons (program captureAssignments) _ s captured result 4 _ heCapture hhCapture hPopTail
  refine ⟨t+18,result,?_,by omega,hResult,hResultOutput,?_,?_,?_⟩
  · simpa only [NLAUniformPositiveInverseProgram.popSources,
      show 4+1+(t+1+(4+1+(6+1+0))) = t+18 by omega] using hTrace
  · change (run (restoreAssignments q R) {marshaled with pc := 0}).memory = _
    rw [run_memory,hMarshalMemory,hPopMemory,hCaptureMemory]
  · intro i hi
    have hFrame : result.indices i = marshaled.indices i := by
      apply run_index_outside
      simp [restoreAssignments,destination]
      omega
    exact hFrame.trans (marshaledIndex i (by simp;omega) (by omega))
  · intro i hi
    change (run (restoreAssignments q R) {marshaled with pc := 0}).registers i = _
    rw [run_reals,hMarshalReal,hPopReal i hi]
    exact congrFun hCaptureReal i

theorem pop_execution {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (s : MachineState)
    (hpc : s.pc = address scheme 6)
    (hN : s.indices 1100 = d) (hBase : s.indices 1200 = childBase q R base n)
    (hCursor : s.indices 1201 = stack+3) (hDepth : s.indices 1202 = depth+1)
    (hZero : s.indices 1110 = 0) (hOne : s.indices 1111 = 1) (hTwo : s.indices 1112 = 2)
    (hWords : ∀ i < 3, s.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ)) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = address scheme 7 ∧
      ticks ≤ 11*NLANaturalStackFrames.decodeWork [n,stage,d]+58 ∧
      Controls n d stage base stack depth final ∧
      final.indices 1203 = childBase q R base n+2*d*d ∧ final.memory = s.memory ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hControls,hOutput,hMemory,hIndices,hRegisters⟩ :=
    pop_trace q R n d stage base stack depth s hN hBase hCursor hDepth hZero hOne hTwo hWords
  have he := execute_sources scheme 6 ticks (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources,NLAUniformPositiveInverseProgram.popSources]) s result hpc hTrace
  exact ⟨ticks,{result with pc := address scheme 7},he,rfl,ht,
    hControls.with_pc _,hOutput,hMemory,hIndices,hRegisters⟩

theorem pop_execution_local_bound {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (hn : 1 ≤ n) (hStage : stage ≤ 1) (hd : d ≤ n)
    (s : MachineState) (hpc : s.pc = address scheme 6)
    (hN : s.indices 1100 = d) (hBase : s.indices 1200 = childBase q R base n)
    (hCursor : s.indices 1201 = stack+3) (hDepth : s.indices 1202 = depth+1)
    (hZero : s.indices 1110 = 0) (hOne : s.indices 1111 = 1) (hTwo : s.indices 1112 = 2)
    (hWords : ∀ i < 3, s.memory (stack+i) = ([n,stage,d].getD i 0 : ℝ)) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = address scheme 7 ∧
      ticks ≤ 33*n+58 ∧ Controls n d stage base stack depth final ∧
      final.indices 1203 = childBase q R base n+2*d*d ∧ final.memory = s.memory ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,he,hp,ht,hControls,hOutput,hMemory,hIndices,hRegisters⟩ :=
    pop_execution scheme n d stage base stack depth s hpc hN hBase hCursor hDepth hZero hOne hTwo hWords
  have hDecode := return_decode_local n stage d hn hStage hd
  exact ⟨ticks,final,he,hp,by omega,hControls,hOutput,hMemory,hIndices,hRegisters⟩

end NLAPositiveInverseReturns

module

public import SpectralRegularisation.Implementation.PositiveInverseUpperPhaseWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseOutputOperations
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAMatrixMemoryRefinement

theorem zero_output_trace (n d stage base stack depth : ℕ) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution zeroOutputSources s ticks final ∧ ticks ≤ 20*(n*n+1) ∧
      Controls n d stage base stack depth final ∧ readMatrix final.memory (output base n) n = 0 ∧
      (∀ a, a < output base n ∨ output base n+2*n*n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let assignments : List Assignment := [.mul 0 1070 1112]++slotAssignments 16 2
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hCount : arguments.indices 0 = 2*n*n := by
    simp [arguments,assignments,slotAssignments,run,applyAssignment,value,destination,h.square,h.two]
    ring
  have hDestination : arguments.indices 16 = output base n := by
    simp [arguments,assignments,slotAssignments,run,applyAssignment,value,destination,h.square,h.base,output,slot]
    ring
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,slotAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  obtain ⟨t,final,he,hh,hp,ht,hw,hm,hCountFinal,hPointer,hi,hr⟩ := NLAMemoryZero.zeroProgram_correct
    (2*n*n) (output base n) {arguments with pc := 0} rfl hCount hDestination
  have hTail := ChainExecution.cons NLAMemoryZero.zeroProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 4 _ heArgs hhArgs hTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i hI hScratch)
  refine ⟨t+6,final,?_,by nlinarith only [ht,hCountFinal],h.transfer hIndex,readMatrix_zero final.memory (output base n) n hw,?_,hIndex,?_⟩
  · simpa only [zeroOutputSources,show 4+1+(t+1+0) = t+6 by omega] using hTrace
  · intro a ha
    exact (hm a ha).trans (congrFun hMemory a)
  · intro i hi
    exact (hr i hi).trans (congrFun hRegisters i)

theorem output_accumulate_trace (n d stage base stack depth source row column : ℕ) (weight : ℚ)
    (hd : 1 ≤ d) (hn : n = 2*d) (hSource : 6 ≤ source) (hRow : row < 2) (hColumn : column < 2)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (outputAccumulateSources source row column weight) s ticks final ∧
      ticks ≤ 60*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      (∀ i j : Fin d, readBlock final.memory (output base n) n d row column i j =
        readBlock s.memory (output base n) n d row column i j+
          ((weight:ℝ):ℂ)*readMatrix s.memory (slot base n source) d i j) ∧
      (∀ a, (∀ r < d, a < output base n+2*(row*d*n+column*d)+2*n*r ∨
        output base n+2*(row*d*n+column*d)+2*n*r+2*d ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let assignments := dimensionAssignments true++slotAssignments 16 source
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = d ∧ arguments.indices 20 = n ∧ arguments.indices 66 = d ∧
      arguments.indices 16 = slot base n source := by
    simp [arguments,assignments,dimensionAssignments,slotAssignments,run,applyAssignment,value,destination,
      h.child,h.dimension,h.zero,h.base,h.square,slot,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 74 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,dimensionAssignments,slotAssignments,destination]
    omega
  let addressed := blockAddressOutcome {arguments with pc := 0} 17 1200 1100 2 row column
  have heAddress := blockAddress_execute 17 1200 1100 2 row column {arguments with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hhAddress : Halted (blockAddressProgram 17 1200 1100 2 row column) addressed := by
    simp [Halted,addressed,blockAddressOutcome,blockAddressProgram]
  have hDestination : addressed.indices 17 = output base n+2*(row*d*n+column*d) := by
    simp [addressed,blockAddressOutcome,argumentIndex 1200 (by decide) (by decide),
      argumentIndex 1100 (by decide) (by decide),h.base,h.dimension,hValues.2.2.1,output,slot]
    ring
  have addressIndex (i : ℕ) (hi : 74 ≤ i) (hScratch : i ≠ 1072) : addressed.indices i = s.indices i := by
    simp [addressed,blockAddressOutcome,show i ≠ 71 by omega,show i ≠ 72 by omega,
      show i ≠ 73 by omega,show i ≠ 17 by omega,argumentIndex i hi hScratch]
  have hSourceValue : addressed.indices 16 = slot base n source := by
    simpa [addressed,blockAddressOutcome] using hValues.2.2.2
  have hM : addressed.indices 0 = d := by simpa [addressed,blockAddressOutcome] using hValues.1
  have hStride : addressed.indices 20 = n := by simpa [addressed,blockAddressOutcome] using hValues.2.1
  have hMemory : addressed.memory = s.memory := run_memory _ _
  have hRegisters : addressed.registers = s.registers := run_reals _ _
  let weighted : MachineState := {addressed with pc := 1,registers := Function.update addressed.registers 8 (weight:ℝ)}
  have heLiteral : execute [.literal 8 weight 1,.halt] 1 {addressed with pc := 0} = some weighted := by
    simp [execute,step,weighted]
  have hhLiteral : Halted [.literal 8 weight 1,.halt] weighted := rfl
  have hSeparate : output base n+2*(row*d*n+column*d)+2*n*d ≤ slot base n source := by
    have hg := gather_separate (output base n) n d row column (source-2) hd hn hRow hColumn (by omega)
    have hSlot : slot (output base n) n (source-2) = slot base n source := by
      have hs : source-2+2 = source := by omega
      dsimp only [slot,output]
      calc
        base+2*n*n+(source-2)*n*n = base+(source-2+2)*n*n := by ring
        _ = base+source*n*n := by rw [hs]
    simpa only [hSlot] using hg
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := accumulate_block_correct d n (slot base n source)
    (output base n) row column {weighted with pc := 0} (by omega) (Or.inr hSeparate)
      rfl hM hStride hSourceValue hDestination
  have hTail := ChainExecution.cons NLARealWeightedBlockAxpy.blockAxpyProgram [] weighted final final t 0 he hh (ChainExecution.nil final)
  have hLiteralTail := ChainExecution.cons [.literal 8 weight 1,.halt] _ addressed weighted final 1 _ heLiteral hhLiteral hTail
  have hAddressTail := ChainExecution.cons (blockAddressProgram 17 1200 1100 2 row column) _ arguments addressed final 12 _ heAddress hhAddress hLiteralTail
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 6 _ heArgs hhArgs hAddressTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (addressIndex i (by omega) hScratch)
  refine ⟨t+23,final,?_,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [outputAccumulateSources,show 6+1+(12+1+(1+1+(t+1+0))) = t+23 by omega] using hTrace
  · have hSquare := Nat.mul_self_le_mul_self (show d ≤ n by omega)
    nlinarith only [ht,hSquare]
  · intro i j
    simpa [weighted,hMemory] using hw i j
  · intro a ha
    exact (hm a ha).trans (congrFun hMemory a)
  · intro i hi
    have hWeighted : weighted.registers i = addressed.registers i := by
      simp [weighted,Function.update_of_ne (by omega : i ≠ 8)]
    exact (hr i (by omega)).trans (hWeighted.trans (congrFun hRegisters i))

end NLAPositiveInverseOutputOperations

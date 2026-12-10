module

public import SpectralRegularisation.Implementation.PositiveInverseProductsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseLinearOperations
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAMatrixMemoryRefinement

theorem copy_slots_trace (n d stage base stack depth source target : ℕ) (hD : d ≤ n)
    (hApart : source+2 ≤ target ∨ target+2 ≤ source) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (copySlotsSources source target) s ticks final ∧
      ticks ≤ 50*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n target) d = readMatrix s.memory (slot base n source) d ∧
      (∀ a, a < slot base n target ∨ slot base n target+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let assignments := dimensionAssignments false++slotAssignments 16 source++slotAssignments 17 target
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = d ∧ arguments.indices 20 = d ∧
      arguments.indices 16 = slot base n source ∧ arguments.indices 17 = slot base n target := by
    simp [arguments,assignments,dimensionAssignments,slotAssignments,run,applyAssignment,value,destination,
      h.child,h.zero,h.base,h.square,slot,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,dimensionAssignments,slotAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  have hSeparate : slot base n target+2*d*d ≤ slot base n source ∨
      slot base n source+2*d*d ≤ slot base n target := by
    rcases hApart with hApart|hApart
    · exact Or.inr (slot_gap base n d source target hD hApart)
    · exact Or.inl (slot_gap base n d target source hD hApart)
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := gather_block_correct d d (slot base n source) 0 0
    (slot base n target) {arguments with pc := 0} (by omega) (by simpa using hSeparate)
      rfl hValues.1 hValues.2.1 (by simpa using hValues.2.2.1) hValues.2.2.2
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 9 _ heArgs hhArgs hTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i hI hScratch)
  refine ⟨t+11,final,?_,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [copySlotsSources,show 9+1+(t+1+0) = t+11 by omega] using hTrace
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

theorem weighted_trace (n d stage base stack depth source target : ℕ) (weight : ℚ) (hD : d ≤ n)
    (hApart : source+2 ≤ target ∨ target+2 ≤ source) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (weightedSources source target weight) s ticks final ∧
      ticks ≤ 50*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n target) d = readMatrix s.memory (slot base n target) d+
        ((weight:ℝ):ℂ) • readMatrix s.memory (slot base n source) d ∧
      (∀ a, a < slot base n target ∨ slot base n target+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let assignments := dimensionAssignments false++slotAssignments 16 source++slotAssignments 17 target
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = d ∧ arguments.indices 20 = d ∧
      arguments.indices 16 = slot base n source ∧ arguments.indices 17 = slot base n target := by
    simp [arguments,assignments,dimensionAssignments,slotAssignments,run,applyAssignment,value,destination,
      h.child,h.zero,h.base,h.square,slot,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,dimensionAssignments,slotAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  let weighted : MachineState := {arguments with pc := 1,registers := Function.update arguments.registers 8 (weight:ℝ)}
  have heLiteral : execute [.literal 8 weight 1,.halt] 1 {arguments with pc := 0} = some weighted := by
    simp [execute,step,weighted]
  have hhLiteral : Halted [.literal 8 weight 1,.halt] weighted := rfl
  have hSeparate : slot base n source+2*d*d ≤ slot base n target ∨
      slot base n target+2*d*d ≤ slot base n source := by
    rcases hApart with hApart|hApart
    · exact Or.inl (slot_gap base n d source target hD hApart)
    · exact Or.inr (slot_gap base n d target source hD hApart)
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := accumulate_block_correct d d (slot base n source)
    (slot base n target) 0 0 {weighted with pc := 0} (by omega) (by simpa using hSeparate)
      rfl hValues.1 hValues.2.1 hValues.2.2.1 (by simpa using hValues.2.2.2)
  have hTail := ChainExecution.cons NLARealWeightedBlockAxpy.blockAxpyProgram [] weighted final final t 0 he hh (ChainExecution.nil final)
  have hLiteralTail := ChainExecution.cons [.literal 8 weight 1,.halt] _ arguments weighted final 1 _ heLiteral hhLiteral hTail
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 9 _ heArgs hhArgs hLiteralTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i hI hScratch)
  refine ⟨t+13,final,?_,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [weightedSources,show 9+1+(1+1+(t+1+0)) = t+13 by omega] using hTrace
  · have hSquare := Nat.mul_self_le_mul_self hD
    nlinarith only [ht,hSquare]
  · ext i j
    simpa [NLAMatrixMemoryRefinement.readBlock,NLAMatrixMemoryRefinement.readMatrix,weighted,hMemory,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hw i j
  · intro a ha
    apply Eq.trans (hm a ?_) (congrFun hMemory a)
    intro r hr
    rcases ha with ha|ha
    · exact Or.inl (by omega)
    · have hRow := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hr)
      exact Or.inr (by nlinarith only [ha,hRow])
  · intro i hI
    have hWeighted : weighted.registers i = arguments.registers i := by
      simp [weighted,Function.update_of_ne (by omega : i ≠ 8)]
    exact (hr i (by omega)).trans (hWeighted.trans (congrFun hRegisters i))

end NLAPositiveInverseLinearOperations

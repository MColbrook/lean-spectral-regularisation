module

public import SpectralRegularisation.Implementation.PositiveInverseReturnsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseResultCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAMatrixMemoryRefinement

/-- On return, the actual child output is copied into a parent slot. Parent
inputs and all memory outside the destination interval are preserved. -/
theorem child_output_trace (q R n d stage base stack depth target : ℕ)
    (hD : d ≤ n) (hTarget : target ≤ 26) (s : MachineState)
    (h : Controls n d stage base stack depth s)
    (hOutput : s.indices 1203 = childBase q R base n+2*d*d) :
    ∃ ticks final, ChainExecution (copyChildOutputSources target) s ticks final ∧
      ticks ≤ 50*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n target) d =
        readMatrix s.memory (childBase q R base n+2*d*d) d ∧
      (∀ a, a < slot base n target ∨ slot base n target+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let assignments := dimensionAssignments false++[.add 16 1203 1110]++slotAssignments 17 target
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have hValues : arguments.indices 0 = d ∧ arguments.indices 20 = d ∧
      arguments.indices 16 = childBase q R base n+2*d*d ∧ arguments.indices 17 = slot base n target := by
    simp [arguments,assignments,dimensionAssignments,slotAssignments,run,applyAssignment,value,destination,
      h.child,h.zero,h.base,h.square,hOutput,slot,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [assignments,dimensionAssignments,slotAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  have hBefore : slot base n target+2*d*d ≤ childBase q R base n+2*d*d := by
    have hLow := (source_slot_before_product base n d target hD hTarget).trans
      ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))
    omega
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := gather_block_correct d d
    (childBase q R base n+2*d*d) 0 0 (slot base n target) {arguments with pc := 0}
      (by omega) (Or.inl (by simpa using hBefore)) rfl hValues.1 hValues.2.1
      (by simpa using hValues.2.2.1) hValues.2.2.2
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 7 _ heArgs hhArgs hTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i hI hScratch)
  refine ⟨t+9,final,?_,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [copyChildOutputSources,show 7+1+(t+1+0) = t+9 by omega] using hTrace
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

end NLAPositiveInverseResultCopy

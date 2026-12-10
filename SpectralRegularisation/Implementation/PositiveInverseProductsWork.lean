module

public import SpectralRegularisation.Implementation.PositiveInverseResultCopyWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseProducts
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAMatrixMemoryRefinement

/-- Each internal multiplication calls the complete checked uniform backend,
including its literal coefficient table, padding, recursion and crop. -/
theorem product_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n d stage base stack depth left right : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n)
    (hLeft : left ≤ 26) (hRight : right ≤ 26) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (productSources scheme left right) s ticks final ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R d+12 ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (productScratch base n) d =
        readMatrix s.memory (slot base n left) d*readMatrix s.memory (slot base n right) d ∧
      (∀ a, a < productScratch base n ∨ childBase q R base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := run (matrixArguments left right) {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct (matrixArguments left right) {s with pc := 0} rfl
  have hValues : arguments.indices 1004 = d ∧ arguments.indices 1005 = slot base n left ∧
      arguments.indices 1006 = slot base n right ∧ arguments.indices 1007 = productScratch base n := by
    simp [arguments,matrixArguments,slotAssignments,run,applyAssignment,value,destination,
      h.child,h.zero,h.base,h.square,slot,productScratch,Nat.mul_assoc]
  have argumentIndex (i : ℕ) (hi : 1063 ≤ i) (hScratch : i ≠ 1072) : arguments.indices i = s.indices i := by
    apply run_index_outside
    simp [matrixArguments,slotAssignments,destination]
    omega
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  obtain ⟨t,final,he,hh,hp,ht,hw,hm,hi,hr⟩ := NLAUniformMatrixRoot.rootProgram_correct scheme hq d
    (slot base n left) (slot base n right) (productScratch base n) {arguments with pc := 0}
      rfl hValues.1 hValues.2.1 hValues.2.2.1 hValues.2.2.2
  have hTail := ChainExecution.cons (NLAUniformMatrixRoot.rootProgram scheme) [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program (matrixArguments left right)) _ s arguments final 10 _ heArgs hhArgs hTail
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i hI).trans (argumentIndex i hI hScratch)
  have hA := source_slot_before_product base n d left hD hLeft
  have hB := source_slot_before_product base n d right hD hRight
  have hRaw := rawEnd_product base n d (slot base n left) (slot base n right) hA hB
  have hWorkspace := fast_workspace_before_child q R base n d (slot base n left) (slot base n right)
    hq hn hd hD hA hB
  have hOutput := product_output_before_child q R base n d hD
  refine ⟨t+12,final,?_,by simpa only [NLAUniformMatrixRoot.rootClock] using Nat.add_le_add_right ht 12,
    h.transfer hIndex,?_,?_,hIndex,?_⟩
  · simpa only [productSources,show 10+1+(t+1+0) = t+12 by omega] using hTrace
  · simpa only [hMemory] using hw
  · intro a ha
    apply Eq.trans (hm a (by omega) ?_) (congrFun hMemory a)
    change a < NLAMatrixRootSetup.rawEnd d (slot base n left) (slot base n right) (productScratch base n) ∨
      NLAUniformMatrixRoot.workspaceEnd q R d (slot base n left) (slot base n right) (productScratch base n) ≤ a
    rw [hRaw]
    omega
  · intro i hI
    exact (hr i hI).trans (congrFun hRegisters i)

end NLAPositiveInverseProducts

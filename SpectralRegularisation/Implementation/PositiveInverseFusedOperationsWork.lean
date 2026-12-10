module

public import SpectralRegularisation.Implementation.PositiveInverseLinearOperationsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseFusedOperations
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseLinearOperations NLAPositiveInverseProducts NLAMatrixMemoryRefinement

theorem preserve_slot (before after : ℕ → ℝ) (base n d target kept : ℕ) (hD : d ≤ n)
    (hApart : kept+2 ≤ target ∨ target+2 ≤ kept)
    (hm : ∀ a, a < slot base n target ∨ slot base n target+2*d*d ≤ a → after a = before a) :
    readMatrix after (slot base n kept) d = readMatrix before (slot base n kept) d := by
  apply NLAUniformMatrixSchedulerTerms.readMatrix_congr
  intro j hj
  apply hm
  rcases hApart with hApart|hApart
  · exact Or.inl (by have hg := slot_gap base n d kept target hD hApart;omega)
  · exact Or.inr (by have hg := slot_gap base n d target kept hD hApart;omega)

theorem preserve_product_slot (before after : ℕ → ℝ) (q R base n d target kept : ℕ)
    (hD : d ≤ n) (hKept : kept ≤ 26) (hApart : kept+2 ≤ target ∨ target+2 ≤ kept)
    (hm : ∀ a, (a < slot base n target ∨ slot base n target+2*d*d ≤ a) →
      (a < productScratch base n ∨ childBase q R base n ≤ a) → after a = before a) :
    readMatrix after (slot base n kept) d = readMatrix before (slot base n kept) d := by
  apply NLAUniformMatrixSchedulerTerms.readMatrix_congr
  intro j hj
  apply hm
  · rcases hApart with hApart|hApart
    · exact Or.inl (by have hg := slot_gap base n d kept target hD hApart;omega)
    · exact Or.inr (by have hg := slot_gap base n d target kept hD hApart;omega)
  · exact Or.inl (by have hg := source_slot_before_product base n d kept hD hKept;omega)

theorem product_store_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n d stage base stack depth left right target : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n)
    (hLeft : left ≤ 26) (hRight : right ≤ 26) (hTarget : target ≤ 26) (s : MachineState)
    (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (productAndStoreSources scheme left right target) s ticks final ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R d+62*(n*n+1) ∧
      Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n target) d =
        readMatrix s.memory (slot base n left) d*readMatrix s.memory (slot base n right) d ∧
      (∀ a, (a < slot base n target ∨ slot base n target+2*d*d ≤ a) →
        (a < productScratch base n ∨ childBase q R base n ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t1,product,hProduct,ht1,hProductControls,hValue,hProductMemory,hProductIndex,hProductReal⟩ :=
    product_trace scheme hq n d stage base stack depth left right hn hd hD hLeft hRight s h
  obtain ⟨t2,final,hCopy,ht2,hFinal,hCopyValue,hCopyMemory,hCopyIndex,hCopyReal⟩ :=
    copy_slots_trace n d stage base stack depth 28 target hD (Or.inr (by omega)) product hProductControls
  have hTrace := NLAMatrixLinearForms.chainExecution_append hProduct hCopy
  refine ⟨t1+t2,final,hTrace,by omega,hFinal,?_,?_,?_,?_⟩
  · simpa only [productScratch] using hCopyValue.trans hValue
  · intro a ha hp
    exact (hCopyMemory a ha).trans (hProductMemory a hp)
  · intro i hi hs
    exact (hCopyIndex i hi hs).trans (hProductIndex i hi hs)
  · intro i hi
    exact (hCopyReal i (by omega)).trans (hProductReal i hi)

end NLAPositiveInverseFusedOperations

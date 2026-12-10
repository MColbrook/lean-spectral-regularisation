module

public import SpectralRegularisation.Implementation.PositiveInverseSchurPhaseWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseUpperPhase
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseFusedOperations NLAMatrixMemoryRefinement

/-- After the second recursive inverse, three actual fast products form the
off-diagonal blocks and the correction to the leading inverse block. -/
theorem upper_phase_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n d stage base stack depth : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (sources scheme 12) s ticks final ∧
      ticks ≤ 3*NLAUniformMatrixRoot.rootClock q R d+200*(n*n+1) ∧
      Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n 22) d =
        readMatrix s.memory (slot base n 14) d*readMatrix s.memory (slot base n 20) d ∧
      readMatrix final.memory (slot base n 24) d =
        readMatrix s.memory (slot base n 20) d*readMatrix s.memory (slot base n 16) d ∧
      readMatrix final.memory (slot base n 26) d =
        (readMatrix s.memory (slot base n 14) d*readMatrix s.memory (slot base n 20) d)*
          readMatrix s.memory (slot base n 16) d ∧
      (∀ a, a < slot base n 22 ∨ childBase q R base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t1,s1,he1,ht1,h1,hU,hm1,hi1,hr1⟩ := product_store_trace scheme hq n d stage base stack depth
    14 20 22 hn hd hD (by decide) (by decide) (by decide) s h
  obtain ⟨t2,s2,he2,ht2,h2,hV,hm2,hi2,hr2⟩ := product_store_trace scheme hq n d stage base stack depth
    20 16 24 hn hd hD (by decide) (by decide) (by decide) s1 h1
  have low1 (offset : ℕ) (hOffset : offset+2 ≤ 22) :
      readMatrix s1.memory (slot base n offset) d = readMatrix s.memory (slot base n offset) d := by
    exact preserve_product_slot s.memory s1.memory q R base n d 22 offset hD (by omega) (Or.inl hOffset) hm1
  rw [low1 20 (by decide),low1 16 (by decide)] at hV
  have hU2 := (preserve_product_slot s1.memory s2.memory q R base n d 24 22 hD (by decide)
    (Or.inl (by decide)) hm2).trans hU
  obtain ⟨t3,final,he3,ht3,h3,hW,hm3,hi3,hr3⟩ := product_store_trace scheme hq n d stage base stack depth
    22 16 26 hn hd hD (by decide) (by decide) (by decide) s2 h2
  have hQ2 := (preserve_product_slot s1.memory s2.memory q R base n d 24 16 hD (by decide)
    (Or.inl (by decide)) hm2).trans (low1 16 (by decide))
  rw [hU2,hQ2] at hW
  have hTrace := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append he1 he2) he3
  refine ⟨t1+t2+t3,final,?_,by omega,h3,?_,?_,hW,?_,?_,?_⟩
  · simpa only [sources,List.append_assoc] using hTrace
  · exact (preserve_product_slot s2.memory final.memory q R base n d 26 22 hD (by decide)
      (Or.inl (by decide)) hm3).trans hU2
  · exact (preserve_product_slot s2.memory final.memory q R base n d 26 24 hD (by decide)
      (Or.inl (by decide)) hm3).trans hV
  · intro a ha
    have hScratch : a < productScratch base n ∨ childBase q R base n ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base n 22 28 (by decide)))
      · exact Or.inr ha
    have hApart (target : ℕ) (hLow : 22 ≤ target) (hHigh : target ≤ 26) :
        a < slot base n target ∨ slot base n target+2*d*d ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base n 22 target hLow))
      · exact Or.inr (((source_slot_before_product base n d target hD hHigh).trans
          ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))).trans ha)
    exact (hm3 a (hApart 26 (by decide) (by decide)) hScratch).trans
      ((hm2 a (hApart 24 (by decide) (by decide)) hScratch).trans
        (hm1 a (hApart 22 (by decide) (by decide)) hScratch))
  · intro i hi hs
    exact (hi3 i hi hs).trans ((hi2 i hi hs).trans (hi1 i hi hs))
  · intro i hi
    exact (hr3 i hi).trans ((hr2 i hi).trans (hr1 i hi))

end NLAPositiveInverseUpperPhase

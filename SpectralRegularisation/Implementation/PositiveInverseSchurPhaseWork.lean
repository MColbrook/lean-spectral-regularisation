module

public import SpectralRegularisation.Implementation.PositiveInverseFusedOperationsWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseSchurPhase
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseLinearOperations NLAPositiveInverseProducts NLAPositiveInverseFusedOperations
open NLAMatrixMemoryRefinement

/-- The first post-return phase actually forms P=KB, Q=CK and S=D-QB.
The matrices K,B,C,D are the ordinary arrays in their parent slots. -/
theorem schur_phase_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n d stage base stack depth : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (sources scheme 9) s ticks final ∧
      ticks ≤ 3*NLAUniformMatrixRoot.rootClock q R d+250*(n*n+1) ∧
      Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n 14) d =
        readMatrix s.memory (slot base n 12) d*readMatrix s.memory (slot base n 6) d ∧
      readMatrix final.memory (slot base n 16) d =
        readMatrix s.memory (slot base n 8) d*readMatrix s.memory (slot base n 12) d ∧
      readMatrix final.memory (slot base n 18) d = readMatrix s.memory (slot base n 10) d-
        (readMatrix s.memory (slot base n 8) d*readMatrix s.memory (slot base n 12) d)*
          readMatrix s.memory (slot base n 6) d ∧
      (∀ a, a < slot base n 14 ∨ childBase q R base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t1,s1,he1,ht1,h1,hP,hm1,hi1,hr1⟩ := product_store_trace scheme hq n d stage base stack depth
    12 6 14 hn hd hD (by decide) (by decide) (by decide) s h
  obtain ⟨t2,s2,he2,ht2,h2,hQ,hm2,hi2,hr2⟩ := product_store_trace scheme hq n d stage base stack depth
    8 12 16 hn hd hD (by decide) (by decide) (by decide) s1 h1
  have low1 (offset : ℕ) (hOffset : offset+2 ≤ 14) :
      readMatrix s1.memory (slot base n offset) d = readMatrix s.memory (slot base n offset) d := by
    exact preserve_product_slot s.memory s1.memory q R base n d 14 offset hD (by omega) (Or.inl hOffset) hm1
  rw [low1 8 (by decide),low1 12 (by decide)] at hQ
  have hP2 := (preserve_product_slot s1.memory s2.memory q R base n d 16 14 hD (by decide) (Or.inl (by decide)) hm2).trans hP
  obtain ⟨t3,s3,he3,ht3,h3,hQB,hm3,hi3,hr3⟩ := product_trace scheme hq n d stage base stack depth
    16 6 hn hd hD (by decide) (by decide) s2 h2
  have low2 (offset : ℕ) (hOffset : offset+2 ≤ 14) :
      readMatrix s2.memory (slot base n offset) d = readMatrix s.memory (slot base n offset) d := by
    exact (preserve_product_slot s1.memory s2.memory q R base n d 16 offset hD (by omega)
      (Or.inl (by omega)) hm2).trans (low1 offset hOffset)
  rw [hQ,low2 6 (by decide)] at hQB
  have low3 (offset : ℕ) (hOffset : offset ≤ 26) :
      readMatrix s3.memory (slot base n offset) d = readMatrix s2.memory (slot base n offset) d := by
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s2.memory s3.memory (slot base n offset) d
      (productScratch base n) (source_slot_before_product base n d offset hD hOffset) (by intro a ha;exact hm3 a (Or.inl ha))
  obtain ⟨t4,s4,he4,ht4,h4,hCopy,hm4,hi4,hr4⟩ := copy_slots_trace n d stage base stack depth
    10 18 hD (Or.inl (by decide)) s3 h3
  rw [low3 10 (by decide),low2 10 (by decide)] at hCopy
  have hQB4 := (preserve_slot s3.memory s4.memory base n d 18 28 hD (Or.inr (by decide)) hm4)
  change readMatrix s4.memory (productScratch base n) d = readMatrix s3.memory (productScratch base n) d at hQB4
  obtain ⟨t5,final,he5,ht5,h5,hS,hm5,hi5,hr5⟩ := weighted_trace n d stage base stack depth
    28 18 (-1) hD (Or.inr (by decide)) s4 h4
  dsimp only [productScratch] at hQB4 hQB
  rw [hCopy,hQB4,hQB] at hS
  have hSValue : readMatrix final.memory (slot base n 18) d = readMatrix s.memory (slot base n 10) d-
      (readMatrix s.memory (slot base n 8) d*readMatrix s.memory (slot base n 12) d)*
        readMatrix s.memory (slot base n 6) d := by simpa [sub_eq_add_neg] using hS
  have hTrace := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append
        (NLAMatrixLinearForms.chainExecution_append he1 he2) he3) he4) he5
  refine ⟨t1+t2+t3+t4+t5,final,?_,by omega,h5,?_,?_,hSValue,?_,?_,?_⟩
  · simpa only [sources,List.append_assoc] using hTrace
  · exact (preserve_slot s4.memory final.memory base n d 18 14 hD (Or.inl (by decide)) hm5).trans
      ((preserve_slot s3.memory s4.memory base n d 18 14 hD (Or.inl (by decide)) hm4).trans
        ((low3 14 (by decide)).trans hP2))
  · exact (preserve_slot s4.memory final.memory base n d 18 16 hD (Or.inl (by decide)) hm5).trans
      ((preserve_slot s3.memory s4.memory base n d 18 16 hD (Or.inl (by decide)) hm4).trans
        ((low3 16 (by decide)).trans hQ))
  · intro a ha
    have hScratch : a < productScratch base n ∨ childBase q R base n ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base n 14 28 (by decide)))
      · exact Or.inr ha
    have hApart (target : ℕ) (hLow : 14 ≤ target) (hHigh : target ≤ 26) :
        a < slot base n target ∨ slot base n target+2*d*d ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base n 14 target hLow))
      · exact Or.inr (((source_slot_before_product base n d target hD hHigh).trans
          ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))).trans ha)
    exact (hm5 a (hApart 18 (by decide) (by decide))).trans
      ((hm4 a (hApart 18 (by decide) (by decide))).trans
        ((hm3 a hScratch).trans ((hm2 a (hApart 16 (by decide) (by decide)) hScratch).trans
          (hm1 a (hApart 14 (by decide) (by decide)) hScratch))))
  · intro i hi hs
    exact (hi5 i hi hs).trans ((hi4 i hi hs).trans ((hi3 i hi hs).trans ((hi2 i hi hs).trans (hi1 i hi hs))))
  · intro i hi
    exact (hr5 i hi).trans ((hr4 i (by omega)).trans ((hr3 i hi).trans ((hr2 i hi).trans (hr1 i hi))))

end NLAPositiveInverseSchurPhase

module

public import SpectralRegularisation.Implementation.SourceSavedAdjointPaddingProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceSavedAdjointPaddingTrace
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceRecoveryLayout NLASourceRecoveryCache NLASourceSavedAdjointPaddingProgram
  NLARectangularCropRoot NLAStructuredInverseRawInput NLASourceStructuredGramAlgebra
  NLASourceInverseRecoveryAlgebra
open scoped ComplexConjugate

/-- Both factors are padded from the earlier actually computed private adjoints.
The zero table is physically written. The final source caller derives these
private input arrays; this continuation supplies no table or padding oracle. -/
theorem padding_trace (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution paddingSources s ticks final ∧ ticks ≤ paddingClock n w ∧
      readRect final.memory (paddedLeft n w y u v anchor) n (w+w)=columnPad (readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w) ∧
      readRect final.memory (paddedRight n w y u v anchor) (w+w) n=rowPad (readRect s.memory (NLASourceGramLayout.adjointU n w y u v anchor) w n) ∧
      Caches n w y u v anchor final ∧
      (∀ x<savedAdjointU n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have hBefore : NLASourceGramLayout.adjointU n w y u v anchor+2*w*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      NLASourceGramLayout.negativeAdjointV n w y u v anchor+2*n*w ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,NLASourceGramLayout.negativeAdjointV,NLASourceGramLayout.generatorRight,
      NLASourceGramLayout.generatorLeft,NLASourceGramLayout.stacked,NLASourceGramLayout.negativeV,
      NLASourceGramLayout.thinProduct,NLASourceGramLayout.adjointU,NLASourceGramLayout.adjointY,NLASourceGramLayout.rightNodes]
    constructor
    · nlinarith
    · omega
  have hGramStop : NLASourceGramLayout.gram n w y u v anchor ≤ rawStop n w y u v anchor :=
    (Nat.le_add_right _ (2*n*n)).trans (raw_ends n w y u v anchor).1
  have hRaw := And.intro (hBefore.1.trans hGramStop) (hBefore.2.trans hGramStop)
  have hStop : rawStop n w y u v anchor ≤ savedAdjointU n w y u v anchor := by
    dsimp [savedAdjointU,negativeLeft,rightProduct,leftProduct]
    omega
  have hUEnd := hRaw.1.trans hStop
  have hVEnd := hRaw.2.trans hStop
  have hAdjEnd : savedAdjointU n w y u v anchor+2*w*n ≤ negativeV n w y u v anchor := by
    dsimp [negativeV]
    nlinarith
  have hNegEnd : negativeV n w y u v anchor+2*w*n ≤ zeroTable n w y u v anchor := by
    dsimp [zeroTable]
    nlinarith
  have hZeroEnd : zeroTable n w y u v anchor+2*w*n ≤ paddedStack n w y u v anchor := by
    dsimp [paddedStack]
    nlinarith
  have hStackEnd : paddedStack n w y u v anchor+2*(w+w)*n ≤ paddedLeft n w y u v anchor := by
    dsimp [paddedLeft,wideWords]
    nlinarith
  have hPadEnd : paddedLeft n w y u v anchor+2*n*(w+w) ≤ paddedRight n w y u v anchor := by rfl
  obtain ⟨hCountCopy,hSourceCopy,hOutputCopy⟩ :=
    adjoint_inputs _ _ _ _ _ _ {s with pc:=0} (reset_cache _ _ _ _ _ _ s h)
  obtain ⟨tAdj,adj,heAdj,htAdj,hAdj,hmAdj,hiAdj,hrAdj⟩ :=
    NLASourceRecoveryCopyCall.copy_call 8000 (by decide) adjointArguments adjoint_low w n
      (NLASourceGramLayout.adjointU n w y u v anchor) (savedAdjointU n w y u v anchor) s
      hCountCopy hSourceCopy hOutputCopy (Or.inr hUEnd)
  have hAdjCache := cache_transfer_high _ _ _ _ _ _ h hiAdj
  have hVAdj : readRect adj.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w=
      readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w :=
    readRect_prefix s.memory adj.memory _ _ _ _ hVEnd hmAdj
  obtain ⟨tNeg,neg,heNeg,htNeg,hNeg,hmNeg,hiNeg,hrNeg⟩ :=
    NLASourceRecoveryArrayCalls.transpose_call 8000 (by decide) negativeArguments negative_low n w
      (NLASourceGramLayout.negativeAdjointV n w y u v anchor) (negativeV n w y u v anchor) adj
      (negative_inputs _ _ _ _ _ _ {adj with pc:=0} (reset_cache _ _ _ _ _ _ adj hAdjCache))
  have hNegCache := cache_transfer_high _ _ _ _ _ _ hAdjCache hiNeg
  have hNegative : readRect neg.memory (negativeV n w y u v anchor) w n= (readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w)ᴴ := by
    rw [hNeg,hVAdj]
  obtain ⟨hCountZero,hOutputZero⟩ :=
    zero_inputs _ _ _ _ _ _ {neg with pc:=0} (reset_cache _ _ _ _ _ _ neg hNegCache)
  obtain ⟨tZero,zeroed,heZero,htZero,hZeroWords,hmZero,hiZero,hrZero⟩ :=
    NLASourceRecoveryArrayCalls.zero_call 8000 (by decide) zeroArguments zero_low (2*w*n)
      (zeroTable n w y u v anchor) neg hCountZero hOutputZero
  have hZeroCache := cache_transfer_high _ _ _ _ _ _ hNegCache hiZero
  have hZero : readRect zeroed.memory (zeroTable n w y u v anchor) w n=0 :=
    NLASourceRecoveryArrayCalls.zero_words_matrix _ _ _ _ hZeroWords
  have hNegativeZero : readRect zeroed.memory (negativeV n w y u v anchor) w n= (readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w)ᴴ := by
    rw [readRect_prefix neg.memory zeroed.memory _ _ _ _ hNegEnd hmZero,hNegative]
  obtain ⟨tStack,stack,heStack,htStack,hStack,hmStack,hiStack,hrStack⟩ :=
    NLASourceRecoveryArrayCalls.stack_call 8000 (by decide) stackArguments stack_low w n
      (negativeV n w y u v anchor) (zeroTable n w y u v anchor) (paddedStack n w y u v anchor)
      zeroed (stack_inputs _ _ _ _ _ _ {zeroed with pc:=0} (reset_cache _ _ _ _ _ _ zeroed hZeroCache))
      (by omega) hZeroEnd
  have hStackCache := cache_transfer_high _ _ _ _ _ _ hZeroCache hiStack
  have hStackValue : readRect stack.memory (paddedStack n w y u v anchor) (w+w) n=
      stackRows ((readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w)ᴴ) 0 := by
    rw [hStack,hNegativeZero,hZero]
  obtain ⟨tLeft,left,heLeft,htLeft,hLeft,hmLeft,hiLeft,hrLeft⟩ :=
    NLASourceRecoveryArrayCalls.transpose_call 8000 (by decide) transposeArguments transpose_low (w+w) n
      (paddedStack n w y u v anchor) (paddedLeft n w y u v anchor) stack
      (transpose_inputs _ _ _ _ _ _ {stack with pc:=0} (reset_cache _ _ _ _ _ _ stack hStackCache))
  have hLeftCache := cache_transfer_high _ _ _ _ _ _ hStackCache hiLeft
  have hLeftValue : readRect left.memory (paddedLeft n w y u v anchor) n (w+w)=
      columnPad (readRect s.memory (NLASourceGramLayout.negativeAdjointV n w y u v anchor) n w) := by
    rw [hLeft,hStackValue]
    rfl
  have hLeftAdj (x : ℕ) (hx : x<negativeV n w y u v anchor) : left.memory x=adj.memory x :=
    (hmLeft x (by omega)).trans ((hmStack x (by omega)).trans ((hmZero x (by omega)).trans (hmNeg x hx)))
  have hSavedAdj : readRect left.memory (savedAdjointU n w y u v anchor) w n=readRect s.memory (NLASourceGramLayout.adjointU n w y u v anchor) w n := by
    rw [readRect_prefix adj.memory left.memory _ _ _ _ hAdjEnd hLeftAdj,hAdj]
  have hLeftZero (x : ℕ) (hx : x<paddedStack n w y u v anchor) : left.memory x=zeroed.memory x :=
    (hmLeft x (by omega)).trans (hmStack x hx)
  have hSavedZero : readRect left.memory (zeroTable n w y u v anchor) w n=0 := by
    rw [readRect_prefix zeroed.memory left.memory _ _ _ _ hZeroEnd hLeftZero,hZero]
  obtain ⟨tRight,final,heRight,htRight,hRight,hmRight,hiRight,hrRight⟩ :=
    NLASourceRecoveryArrayCalls.stack_call 8000 (by decide) rightArguments right_low w n
      (savedAdjointU n w y u v anchor) (zeroTable n w y u v anchor) (paddedRight n w y u v anchor)
      left (right_inputs _ _ _ _ _ _ {left with pc:=0} (reset_cache _ _ _ _ _ _ left hLeftCache))
      (by omega) (by omega)
  have hFinalCache := cache_transfer_high _ _ _ _ _ _ hLeftCache hiRight
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append
        (NLAMatrixLinearForms.chainExecution_append
          (NLAMatrixLinearForms.chainExecution_append heAdj heNeg) heZero) heStack) heLeft) heRight
  refine ⟨tAdj+tNeg+tZero+tStack+tLeft+tRight,final,hAll,?_,?_,?_,hFinalCache,?_,?_,?_⟩
  · dsimp [paddingClock]
    simp only [adjointArguments,negativeArguments,zeroArguments,stackArguments,transposeArguments,rightArguments,
      List.length_cons,List.length_nil] at htAdj htNeg htZero htStack htLeft htRight
    omega
  · rw [readRect_prefix left.memory final.memory _ _ _ _ hPadEnd hmRight,hLeftValue]
  · rw [hRight,hSavedAdj,hSavedZero]
    rfl
  · intro x hx
    exact (hmRight x (by omega)).trans ((hmLeft x (by omega)).trans
      ((hmStack x (by omega)).trans ((hmZero x (by omega)).trans ((hmNeg x (by omega)).trans (hmAdj x hx)))))
  · intro i hi
    exact (hiRight i (by omega)).trans ((hiLeft i (by omega)).trans ((hiStack i (by omega)).trans
      ((hiZero i (by omega)).trans ((hiNeg i (by omega)).trans (hiAdj i (by omega))))))
  · intro i hi
    exact (hrRight i hi).trans ((hrLeft i hi).trans ((hrStack i hi).trans
      ((hrZero i hi).trans ((hrNeg i hi).trans (hrAdj i hi)))))


end NLASourceSavedAdjointPaddingTrace

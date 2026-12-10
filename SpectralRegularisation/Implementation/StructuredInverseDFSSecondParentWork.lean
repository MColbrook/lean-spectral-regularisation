module

public import SpectralRegularisation.Implementation.StructuredInverseDFSSecondCopyWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSAfterReadyWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSecondParent
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseSchurModel NLAStructuredInverseDFSRetained NLAStructuredInverseDFSRawFrames
  NLAStructuredInverseDFSRawFrameClients NLAStructuredInverseDFSPreparedNode
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSSecondCopy NLAStructuredInverseDFSAfterReady

def secondParentClock (q R N n w base : ℕ) : ℕ :=
  NLAStructuredInverseDFSResultCopy.copyClock n+afterReadyClock q R N n w base

def secondParentEnd (q R N n w base : ℕ) : ℕ := max (secondInverse N n w base+2*n*n)
  (max (NLAStructuredInverseAfterChildTrace.workspaceEnd q R (afterData N n w base)) (base+2*(n+n)*(n+n)))

theorem second_parent_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base cursor depth : ℕ) (hSize : N=n+n) (hn : 1 ≤ n) (s : MachineState)
    (h : Controls N n w base 2 cursor depth s) (hCache : CacheValues N n w base s)
    (hRetained : Retained (firstData N n w base) s.memory) (M : CMatrix n)
    (hKM : readRect s.memory (principal N n w base) n n*M=1)
    (hMK : M*readRect s.memory (principal N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hChildLeft : readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n*
      readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n=1)
    (hChildRight : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
      readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=1)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (leftValues (firstData N n w base) s.memory))
    (A : CMatrix (n+n)) (hA : NLAPositiveGramSchur.splitMatrix n n A=fromBlocks M
      (readRect s.memory (upper N n w base) n n) (readRect s.memory (lower N n w base) n n)
      (readRect s.memory (lowerRight N n w base) n n)) :
    ∃ ticks final, ChainExecution (secondAfterSources scheme) s ticks final ∧ ticks ≤ secondParentClock q R N n w base ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory base (n+n)*A=1 ∧
      A*NLAMatrixMemoryRefinement.readMatrix final.memory base (n+n)=1 ∧
      EntryInputs N w base cursor depth final ∧
      (∀ x, x < base ∨ secondParentEnd q R N n w base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tCopy,copied,heCopy,htCopy,hRetCopy,hRetFrame,hRawCopy,hTS,hST,hT,hCoreCopy,hCacheCopy,hmCopy,hiCoreCopy,hiCopy,hrCopy⟩ :=
    second_inverse_copy_trace N n w base hSize s h.toCoreInputs hCache hRetained hChildLeft hChildRight
  have hRead (address rows cols : ℕ) (hs : (address,2*rows*cols) ∈ retainedSpans (firstData N n w base)) :
      readRect copied.memory address rows cols=readRect s.memory address rows cols :=
    readRect_interval_frame s.memory copied.memory address address rows cols (address+2*rows*cols)
      le_rfl le_rfl (hRetFrame (address,2*rows*cols) hs)
  have hK := hRead (principal N n w base) n n (by simp [retainedSpans,inputSpans,firstData])
  have hB := hRead (upper N n w base) n n (by simp [retainedSpans,inputSpans,rawSpans,firstData])
  have hC := hRead (lower N n w base) n n (by simp [retainedSpans,inputSpans,rawSpans,firstData])
  have hD := hRead (lowerRight N n w base) n n (by simp [retainedSpans,inputSpans,rawSpans,firstData])
  have hKMCopy : readRect copied.memory (principal N n w base) n n*M=1 := by rw [hK];exact hKM
  have hMKCopy : M*readRect copied.memory (principal N n w base) n n=1 := by rw [hK];exact hMK
  have hDispCopy := transfer_displacement (firstData N n w base) s.memory copied.memory M hDisp hRawCopy
  obtain ⟨hL,hR⟩ := RawFrame.nodes (firstData N n w base) s.memory copied.memory hRawCopy
  have hApartCopy : ∀ i j : Fin n, leftValues (firstData N n w base) copied.memory i ≠ rightValues (firstData N n w base) copied.memory j := by
    rw [hL,hR];exact hApart
  have hInjectiveCopy : Function.Injective (leftValues (firstData N n w base) copied.memory) := by rw [hL];exact hInjective
  have hACopy : NLAPositiveGramSchur.splitMatrix n n A=fromBlocks M
      (readRect copied.memory (upper N n w base) n n) (readRect copied.memory (lower N n w base) n n)
      (readRect copied.memory (lowerRight N n w base) n n) := by rw [hB,hC,hD];exact hA
  have hControlsCopy := Controls.transfer_core N n w base 2 cursor depth h
    (by intro i hlo hhi;exact hiCoreCopy i hlo (by omega))
  obtain ⟨tAfter,final,heAfter,htAfter,hLeft,hRight,hEntry,hmAfter,hiAfter,hrAfter⟩ :=
    after_ready_trace scheme hq N n w base cursor depth hSize hn copied hControlsCopy hCacheCopy
      hRetCopy M hKMCopy hMKCopy hDispCopy hTS hST hApartCopy hInjectiveCopy A hACopy
  have hAll := NLAMatrixLinearForms.chainExecution_append heCopy heAfter
  have hBounds := first_retained_bounds N n w base hSize
  have hBaseT : base ≤ secondInverse N n w base := by
    have hb := hBounds (principal N n w base,2*n*n) (by simp [retainedSpans,inputSpans,firstData])
    omega
  have hBaseChild : base ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
    dsimp only [NLAStructuredInverseDFSLayout.childBase]
    omega
  refine ⟨tCopy+tAfter,final,?_,Nat.add_le_add htCopy htAfter,hLeft,hRight,hEntry,?_,?_,?_⟩
  · simpa only [secondAfterSources,afterReadySources,List.cons_append,List.nil_append] using hAll
  · intro x hx
    have hOut : x < base ∨ base+2*(n+n)*(n+n) ≤ x := by dsimp [secondParentEnd] at hx;omega
    have hWork : x < NLAStructuredInverseDFSLayout.childBase N n w base ∨
        NLAStructuredInverseAfterChildTrace.workspaceEnd q R (afterData N n w base) ≤ x := by dsimp [secondParentEnd] at hx;omega
    have hCopyOut : x < secondInverse N n w base ∨ secondInverse N n w base+2*n*n ≤ x := by dsimp [secondParentEnd] at hx;omega
    exact (hmAfter x hOut hWork).trans (hmCopy x hCopyOut)
  · intro i hlo;exact (hiAfter i hlo).trans (hiCopy i hlo)
  · intro i hlo;exact (hrAfter i hlo).trans (hrCopy i (by omega))

end NLAStructuredInverseDFSSecondParent


module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationQuotientPrefixWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup NLABrentKungRawSaturationData
  NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationQuotientPrefix
  NLABrentKungRawSaturationFinalization NLABrentKungRawSaturationDivisionSetup

/-- Complete ordinary-input repeated-root saturation. Power, gcd, quotient,
true output degree/count and next arena are computed; coprimality is derived.
The removed divisor is preserved for a subsequent common-zero decision. -/
theorem saturationProgram_correct (power NW NV wbase vbase B : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    let P:=NLAPolynomialRemainderNodeCalls.workCapacity (W.natDegree+1) D.natDegree
    ∃ ticks final,execute (saturationProgram power) ticks initial=some final ∧
      Halted (saturationProgram power) final ∧ final.pc=address power 9 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 27105=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 27106) i=D.coeff i) ∧
      final.indices 27106+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ quotientClock power NW NV W.natDegree D.natDegree+
        (30*P+(normalizationAssignments power).length+finishAssignments.length+21 : ℕ) := by
  obtain ⟨tq,divisorBase,frontier,ready,hQuotRun,hPc,hCache,hP,hWb,hDC,hDB,hDA,
      hPositive,hUpper,hSupport,hWords,hDWords,hDSpan,hLow,hPointerLow,hQuotMemory,hQuotIndices,hQuotReals,hQuotClock⟩:=
    quotient_prefix power NW NV wbase vbase B hPower W v hW hWSupport hVSupport hWBefore hVBefore
      initial hpc hInput hWWords hVWords
  let P:=NLAPolynomialRemainderNodeCalls.workCapacity (W.natDegree+1) (computedDivisor W v).natDegree
  let wb:=frontier+2*((computedDivisor W v).natDegree+1)+2*((computedDivisor W v).natDegree+1)+2*(W.natDegree+1)
  obtain ⟨tf,final,hFinishRun,hHalt,hFinalPc,hCount,hDegree,hBase,hEnd,hB,hCountLe,hCoeff,hMemory,hCacheFrame,hIndices,hReals,hClock⟩:=
    finalization_trace power P wb B (computedModulus W v) (computedModulus_monic W v hW)
      hSupport ready hPc hP hWb hCache.toInputs.arena hWords
  have hSavedDCount : final.indices 27105=(computedDivisor W v).natDegree+1 :=
    (hCacheFrame _ (by decide) (by decide)).trans hDC
  have hSavedDBase : final.indices 27106=divisorBase := (hCacheFrame _ (by decide) (by decide)).trans hDB
  have hCountBound : (computedModulus W v).natDegree+1 ≤ P := by omega
  have hSpan : final.indices 16+2*((computedModulus W v).natDegree+1) ≤ final.indices 17 := by
    rw [hBase,hEnd]
    omega
  have hNewLow : B ≤ wb+2*P := hLow.trans hPointerLow
  have hOldEnd : wb+2*P+2*((computedModulus W v).natDegree+1) ≤
      wb+10*P+NLAToomRootExecution.scratchWords (2^power) P := by omega
  have hDegrees:=computed_degrees W v hW
  refine ⟨tq+tf,final,?_,hHalt,hFinalPc,computedModulus_monic W v hW,computedModulus_coprime W v hW,
    computedDivisor_monic W v hW,computed_factorization W v hW,hCount,hDegree,by omega,?_,hSavedDCount,?_,?_,
    by rw [hBase];exact hNewLow,hSpan,hB,?_,?_,?_,?_⟩
  · rw [execute_add,hQuotRun,Option.bind_some,hFinishRun]
  · simpa only [hBase] using hCoeff
  · intro i hi
    rw [hSavedDBase,NLAPolynomialPadCopy.readComplex_congr divisorBase i
      (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))]
    exact hDWords i hi
  · rw [hSavedDBase,hBase]
    exact hDSpan.trans hPointerLow
  · intro x hx
    have hNew : x < wb+2*P ∨ wb+2*P+2*((computedModulus W v).natDegree+1) ≤ x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le hNewLow)
      · rw [hEnd] at h
        exact Or.inr (hOldEnd.trans h)
    have hOld : x < B ∨ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P ≤ x := by
      simpa only [hEnd] using hx
    rw [hMemory x hNew,hQuotMemory x hOld]
  · intro i hi
    exact (hIndices i hi).trans (hQuotIndices i hi)
  · intro i hi
    exact (hReals i (by omega)).trans (hQuotReals i hi)
  · have hClockF : (tf : ℝ) ≤
        (30*P+(normalizationAssignments power).length+finishAssignments.length+21 : ℕ) := by exact_mod_cast hClock
    push_cast at hClockF ⊢
    linarith

end NLABrentKungRawSaturationExecution
end

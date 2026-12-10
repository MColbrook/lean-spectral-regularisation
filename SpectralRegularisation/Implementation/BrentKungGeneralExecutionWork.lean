module

public import SpectralRegularisation.Implementation.BrentKungGeneralInitializationWork
public import SpectralRegularisation.Implementation.BrentKungGeneralPositiveWork
public import SpectralRegularisation.Implementation.BrentKungGeneralScalarBranchesWork
public import SpectralRegularisation.Implementation.BrentKungGeneralAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungTraceFunctional
  NLABrentKungRawSaturationAlgebra NLABrentKungGeneralAlgebra

def outputCount (W f v : Polynomial ℂ) (e : ℕ) : ℕ := by
  classical
  exact if ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z then 1 else e+1

def outputPolynomial {e : ℕ} (W f v : Polynomial ℂ) (roots : Fin e → ℂ) : Polynomial ℂ := by
  classical
  exact if ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z then 0
    else rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))

def generalClock (backend : UniformBackend) (power NW NV NF dw dd e : ℕ) : ℝ :=
  NLABrentKungRawCommonZeroExecution.rawCommonClock power NW NV NF dw dd+
    (commonAssignments.length+2 : ℕ)+40+
    max 0 (if 0<e then NLABrentKungInverseRepresentativeCost.inverseClock backend power NF NV e else 0)

theorem memory_chain (initial mid final : MachineState) (B C E : ℕ) (hBC : B ≤ C) (hCE : C ≤ E)
    (hOld : ∀ x,x<B ∨ C ≤ x → mid.memory x=initial.memory x)
    (hNew : ∀ x,x<C ∨ E ≤ x → final.memory x=mid.memory x) :
    ∀ x,x<B ∨ E ≤ x → final.memory x=initial.memory x := by
  intro x hx
  rw [hNew x (hx.imp (fun h=>h.trans_le hBC) id),hOld x (hx.imp id (fun h=>hCE.trans h))]

/-- Complete ordinary W/v/f execution, including every zero, constant and
positive-degree case. Saturation, common-root testing and the inverse used by
the trace kernel are computed inside the one fixed code. The separate
resultant identification is not an input or a premise of this execution. -/
theorem generalProgram_correct (backend : UniformBackend) (power NW NV NF wbase vbase fbase B : ℕ)
    (hPower : 0<power) (W v f : Polynomial ℂ) (hW : W ≠ 0)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ roots : Fin M.natDegree → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (generalProgram backend power) ticks initial=some final ∧
      Halted (generalProgram backend power) final ∧ final.pc=address backend power 8 ∧
      final.indices 0=outputCount W f v M.natDegree ∧
      (∀ i<outputCount W f v M.natDegree,
        readComplex final.memory (final.indices 16) i=(outputPolynomial W f v roots).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(outputCount W f v M.natDegree) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ generalClock backend power NW NV NF W.natDegree D.natDegree M.natDegree := by
  classical
  obtain ⟨ti,ready,hPrefix,hReadyPc,hReadyInput,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hFlag,hYes,hNo,hMWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralInitialization.initial_prefix backend power NW NV NF wbase vbase fbase B hPower W v f hW
      hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  let CB:=ready.indices 17
  have hGrow : B ≤ CB := by omega
  have hFReady (i : ℕ) (hi : i<NF) : readComplex ready.memory fbase i=f.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr fbase i
      (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))]
    exact hFWords i hi
  have hVReady (i : ℕ) (hi : i<NV) : readComplex ready.memory vbase i=v.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr vbase i
      (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))]
    exact hVWords i hi
  by_cases hCommon : ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z
  · obtain ⟨roots,hRoots,hNonzero⟩:=exists_computed_roots W v hW
    obtain ⟨final,hSuffix,hPc,hOutCount,hOut,hEnd,hWords,hMem,hIdx,hReg⟩:=
      NLABrentKungGeneralScalarBranches.zero_suffix backend power CB ready hReadyPc (hYes.mpr hCommon) rfl
    refine ⟨roots,hRoots,hNonzero,ti+16,final,?_,root_halted _ _ _ hPc,hPc,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [execute_add,hPrefix,Option.bind_some,hSuffix]
    · simpa only [outputCount,if_pos hCommon] using hOutCount
    · intro i hi
      rw [hOut]
      simpa only [outputPolynomial,if_pos hCommon,C_0] using
        hWords i (by simpa only [outputCount,if_pos hCommon] using hi)
    · rw [hOut]
      exact hGrow
    · simp only [outputCount,if_pos hCommon,hOut,hEnd]
      omega
    · apply memory_chain initial ready final B CB (final.indices 17) hGrow (by omega) hMemory
      intro x hx
      exact hMem x (by simpa only [hEnd] using hx)
    · intro i hi
      exact (hIdx i hi).trans (hIndices i (by omega))
    · intro i hi
      exact (hReg i hi).trans (hReals i hi)
    · have hMax : 0 ≤ max 0 (if 0<(computedModulus W v).natDegree then
          NLABrentKungInverseRepresentativeCost.inverseClock backend power NF NV (computedModulus W v).natDegree else 0) := le_max_left _ _
      dsimp only [generalClock]
      push_cast at hClock ⊢
      linarith
  · have hFlag0 : ready.indices 19=0 := hNo.mpr hCommon
    by_cases he : (computedModulus W v).natDegree=0
    · obtain ⟨roots,hRoots,hNonzero⟩:=exists_computed_roots W v hW
      have hProduct : rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))=1 :=
        rootPolynomial_empty _ he
      obtain ⟨final,hSuffix,hPc,hOutCount,hOut,hEnd,hWords,hMem,hIdx,hReg⟩:=
        NLABrentKungGeneralScalarBranches.one_suffix backend power CB ready hReadyPc hFlag0 (hDegree.trans he) rfl
      refine ⟨roots,hRoots,hNonzero,ti+17,final,?_,root_halted _ _ _ hPc,hPc,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [execute_add,hPrefix,Option.bind_some,hSuffix]
      · simpa only [outputCount,if_neg hCommon,he,Nat.zero_add] using hOutCount
      · intro i hi
        rw [hOut]
        simpa only [outputPolynomial,if_neg hCommon,hProduct,C_1] using
          hWords i (by simpa only [outputCount,if_neg hCommon,he,Nat.zero_add] using hi)
      · rw [hOut]
        exact hGrow
      · simp only [outputCount,if_neg hCommon,he,Nat.zero_add,hOut,hEnd]
        omega
      · apply memory_chain initial ready final B CB (final.indices 17) hGrow (by omega) hMemory
        intro x hx
        exact hMem x (by simpa only [hEnd] using hx)
      · intro i hi
        exact (hIdx i hi).trans (hIndices i (by omega))
      · intro i hi
        exact (hReg i hi).trans (hReals i hi)
      · dsimp only [generalClock]
        simp only [he,lt_self_iff_false,if_false,max_self]
        push_cast at hClock ⊢
        linarith
    · have hPositive : 0<(computedModulus W v).natDegree := by omega
      obtain ⟨roots,hRoots,hNonzero,tc,final,hSuffix,hPc,hOutCount,hWords,hOut,hEnd,hMem,hIdx,hReg,hTime⟩:=
        NLABrentKungGeneralPositive.positive_suffix backend power NW NV NF wbase vbase fbase B (computedModulus W v).natDegree
          (ready.indices 16) CB hPower hPositive f v (computedModulus W v) hFSupport hVSupport hMonic rfl hCoprime
          (hFBefore.trans hGrow) (hVBefore.trans hGrow) hSpan ready hReadyPc hReadyInput hFlag0 hDegree rfl rfl
          hFReady hVReady hMWords
      refine ⟨roots,hRoots,hNonzero,ti+tc,final,?_,root_halted _ _ _ hPc,hPc,?_,?_,hGrow.trans hOut,?_,?_,?_,?_,?_⟩
      · rw [execute_add,hPrefix,Option.bind_some,hSuffix]
      · simpa only [outputCount,if_neg hCommon] using hOutCount
      · simpa only [outputCount,outputPolynomial,if_neg hCommon] using hWords
      · simpa only [outputCount,if_neg hCommon] using hEnd
      · exact memory_chain initial ready final B CB (final.indices 17) hGrow (by omega) hMemory hMem
      · intro i hi
        exact (hIdx i hi).trans (hIndices i (by omega))
      · intro i hi
        exact (hReg i hi).trans (hReals i hi)
      · have hMax:=le_max_right 0 (NLABrentKungInverseRepresentativeCost.inverseClock backend power NF NV (computedModulus W v).natDegree)
        dsimp only [generalClock]
        simp only [if_pos hPositive]
        push_cast at hClock ⊢
        linarith

end NLABrentKungGeneralExecution
end

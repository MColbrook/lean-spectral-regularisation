module

public import SpectralRegularisation.Implementation.BrentKungGeneralCommonCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungRawSaturationAlgebra
  NLABrentKungCommonZeroAlgebra

theorem initial_prefix (backend : UniformBackend) (power NW NV NF wbase vbase fbase B : ℕ) (hPower : 0 < power)
    (W v f : Polynomial ℂ) (hW : W ≠ 0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (generalProgram backend power) ticks initial=some final ∧
      final.pc=address backend power 2 ∧ Inputs NW NV NF wbase vbase fbase B final ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      final.indices 19=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 19=1 ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (final.indices 19=0 ↔ ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 20=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 21) i=D.coeff i) ∧
      final.indices 21+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,29200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungRawCommonZeroExecution.rawCommonClock power NW NV NF W.natDegree D.natDegree+(commonAssignments.length+2 : ℕ) := by
  let args:=prepared backend power 0 1 commonAssignments initial
  have hPc0 : initial.pc=address backend power 0 := by simpa [address] using hpc
  have hArgsRun:=setup_execution backend power 0 1 commonAssignments (by decide) rfl initial hPc0
  have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _ _
  have hOriginalArgs : Inputs NW NV NF wbase vbase fbase B args :=
    inputs_of_frame _ _ _ _ _ _ _ initial args hInput (fun i hi hu=>
      prepared_index _ _ _ _ _ _ _ (by simp [commonAssignments,destination];omega))
  have hArgsInput:=common_values backend power NW NV NF wbase vbase fbase B initial hInput
  obtain ⟨tc,final,hCommonRun,hFinalPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
      hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralCommonCall.common_trace backend power NW NV NF wbase vbase fbase B hPower W v f hW
      hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore args rfl hArgsInput
      (by simpa only [hArgsMem] using hWWords) (by simpa only [hArgsMem] using hVWords)
      (by simpa only [hArgsMem] using hFWords)
  have hOriginalFinal : Inputs NW NV NF wbase vbase fbase B final :=
    inputs_of_frame _ _ _ _ _ _ _ args final hOriginalArgs (fun i hi hu=>hIndices i (by omega))
  refine ⟨(commonAssignments.length+1)+tc,final,?_,hFinalPc,hOriginalFinal,hMonic,hCoprime,hDMonic,
    hFactor,hCount,hDegree,hDegreeLe,hFlag,hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,
    ?_,?_,?_,?_⟩
  · rw [execute_add,hArgsRun,Option.bind_some,hCommonRun]
  · intro x hx
    exact (hMemory x hx).trans (congrFun hArgsMem x)
  · intro i hi
    exact (hIndices i hi).trans (prepared_index backend power 0 1 i commonAssignments initial
      (by simp [commonAssignments,destination];omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers backend power 0 1 commonAssignments initial) i)
  · push_cast at hClock ⊢
    linarith

end NLABrentKungGeneralInitialization
end

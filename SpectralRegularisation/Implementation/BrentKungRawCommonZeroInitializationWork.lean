module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroInitialization
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroSetup
  NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationCost

theorem initial_prefix (power NW NV NF wbase vbase fbase B : ℕ) (hPower : 0 < power)
    (W v f : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (rawCommonZeroProgram power) ticks initial=some final ∧
      final.pc=address power 2 ∧ Inputs NW NV NF wbase vbase fbase B final ∧
      (∀ i < NF,readComplex final.memory fbase i=f.coeff i) ∧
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
      (ticks : ℝ) ≤ saturationClock power NW NV W.natDegree D.natDegree+(saturationAssignments.length+2 : ℕ) := by
  let args:=prepared power 0 1 saturationAssignments initial
  have hPc : initial.pc=address power 0 := hpc
  have hArgsRun:=setup_execution power 0 1 saturationAssignments (by decide) rfl initial hPc
  have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _
  have hSatInputs:=saturation_values power NW NV NF wbase vbase fbase B initial hInput
  have hArgsInput : Inputs NW NV NF wbase vbase fbase B args :=
    setup_inputs_frame power 0 1 NW NV NF wbase vbase fbase B saturationAssignments initial hInput
      (by simp [saturationAssignments,destination])
  obtain ⟨ticks,result,hRun,hPcResult,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawCommonZeroSaturationCall.saturation_trace power NW NV wbase vbase B hPower
      W v hW hWSupport hVSupport hWBefore hVBefore args rfl hSatInputs
      (by simpa only [hArgsMem] using hWWords) (by simpa only [hArgsMem] using hVWords)
  have hResultInput : Inputs NW NV NF wbase vbase fbase B result :=
    inputs_of_frame _ _ _ _ _ _ _ args result hArgsInput (fun i hi hu=>hIndices i (by omega))
  refine ⟨saturationAssignments.length+1+ticks,result,?_,hPcResult,hResultInput,?_,
    hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hWords,hDCount,hDWords,hDSpan,
    hBase,hSpan,hB,?_,?_,?_,?_⟩
  · rw [execute_add,hArgsRun,Option.bind_some,hRun]
  · intro i hi
    rw [NLAPolynomialPadCopy.readComplex_congr fbase i
      (hMemory _ (Or.inl (by omega))) (hMemory _ (Or.inl (by omega)))]
    simpa only [hArgsMem] using hFWords i hi
  · intro x hx
    rw [hMemory x hx,hArgsMem]
  · intro i hi
    exact (hIndices i hi).trans (prepared_index _ _ _ i _ initial
      (by simp [saturationAssignments,destination];omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers _ _ _ _ _) i)
  · push_cast
    linarith

end NLABrentKungRawCommonZeroInitialization
end

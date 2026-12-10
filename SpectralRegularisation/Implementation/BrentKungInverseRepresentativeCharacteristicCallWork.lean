module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeInversePrefixWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeCharacteristicCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungRepresentativeExecution
  NLABrentKungTraceFunctional

theorem characteristic_trace (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP cap e a inverseBase m front : ℕ) (hk : 2 ≤ 2^power) (he : 0 < e)
    (hA : a+2*NP ≤ front) (hB : inverseBase+2*cap ≤ front) (hMBefore : m+2*(e+1) ≤ front)
    (f inverse v M : Polynomial ℂ) (hf : f.degree < (NP : WithBot ℕ))
    (hInverseSupport : inverse.degree < (cap : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hInverse : M∣v*inverse-1)
    (s : MachineState) (hpc : s.pc=address backend power 5)
    (hInputs : NLABrentKungRepresentativeSetup.Inputs NP cap e a inverseBase m front s)
    (hFWords : ∀ i < NP,readComplex s.memory a i=f.coeff i)
    (hInverseWords : ∀ i < cap,readComplex s.memory inverseBase i=inverse.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 6 ∧ final.indices 0=e+1 ∧
      (∀ i < e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      front ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
      (∀ x,x < front ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,25200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ representativeClock backend (2^power) NP cap e+1 := by
  obtain ⟨roots,hRoots,hNonzero,ticks,result,hr,hh,hPc,hClock,hCount,hPointer,hEnd,hWords,hMem,hIndices,hReals⟩:=
    NLABrentKungRepresentativeFactorization.representativeProgram_rational_product backend (2^power)
      NP cap e a inverseBase m front hk he hA hB hMBefore f inverse v M hf hInverseSupport
      hM hDegree hInverse {s with pc:=0} rfl
      (NLABrentKungRepresentativeSetup.inputs_of_frame _ _ _ _ _ _ _ s _ hInputs (by intro i hi hu;rfl))
      hFWords hInverseWords hMWords
  have hLow : front ≤ productEnd (2^power) NP cap e front := by
    dsimp [productEnd,NLABrentKungRawModularProductGeometry.workspaceEnd,
      NLABrentKungRawModularProductGeometry.productArena,NLABrentKungRawModularProductGeometry.nodeArena]
    omega
  have hOrder:=NLABrentKungCharacteristicGeometry.bases_ordered backend (2^power) e
    (productEnd (2^power) NP cap e front)
  have hSpan : outputBase backend (2^power) NP cap e front+2*(e+1) ≤
      workspaceEnd backend (2^power) NP cap e front := by
    change NLABrentKungCharacteristicSetup.integratedBase backend (2^power) e _+2*(e+1) ≤
      NLABrentKungCharacteristicSetup.workspaceEnd backend (2^power) e _
    rw [NLABrentKungCharacteristicGeometry.integration_end]
    exact hOrder.2.2.1.trans hOrder.2.2.2
  refine ⟨roots,hRoots,hNonzero,ticks+1,callResult backend power 5 6 result,
    execute_call backend power 5 6 (NLABrentKungRepresentativeProgram.representativeProgram backend (2^power))
      (by decide) rfl s result hpc ticks hr hh,rfl,hCount,?_,?_,?_,?_,hIndices,hReals,?_⟩
  · change ∀ i < e+1,readComplex result.memory (result.indices 16) i=_
    simpa only [hPointer] using hWords
  · change front ≤ result.indices 16
    rw [hPointer]
    exact hLow.trans hOrder.1
  · change result.indices 16+2*(e+1) ≤ result.indices 17
    simpa only [hPointer,hEnd] using hSpan
  · change ∀ x,x < front ∨ result.indices 17 ≤ x → result.memory x=s.memory x
    simpa only [hEnd] using hMem

  · push_cast
    linarith

end NLABrentKungInverseRepresentativeCharacteristicCall
end

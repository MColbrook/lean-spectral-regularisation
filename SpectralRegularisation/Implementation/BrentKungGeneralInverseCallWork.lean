module

public import SpectralRegularisation.Implementation.BrentKungGeneralSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralInverseCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungTraceFunctional

theorem inverse_trace (backend : UniformBackend)
    (power NP NV e a b m B : ℕ) (hPower : 0 < power) (he : 0 < e)
    (f v M : Polynomial ℂ) (hf : f.degree < (NP : WithBot ℕ)) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (ha : a+2*NP ≤ B) (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=address backend power 7) (hInputs : NLABrentKungInverseRepresentativeSetup.Inputs NP NV e a b m B s)
    (hFWords : ∀ i < NP,readComplex s.memory a i=f.coeff i)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (generalProgram backend power) ticks s=some final ∧
      final.pc=address backend power 8 ∧ final.indices 0=e+1 ∧
      (∀ i < e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.inverseClock backend power NP NV e+1 := by
  obtain ⟨roots,hRoots,hNonzero,ticks,result,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungInverseRepresentativeExecution.inverseRepresentativeProgram_correct backend power NP NV e a b m B
      hPower he f v M hf hv hM hDegree hCoprime ha hb hm {s with pc:=0} rfl
      ⟨hInputs.numerator_count,hInputs.denominator_count,hInputs.degree,hInputs.numerator,hInputs.denominator,
        hInputs.modulus,hInputs.arena⟩ hFWords hVWords hMWords
  refine ⟨roots,hRoots,hNonzero,ticks+1,callResult backend power 7 8 result,
    execute_call backend power 7 8 (NLABrentKungInverseRepresentativeProgram.inverseRepresentativeProgram backend power)
      (by decide) rfl s result hpc ticks hRun hHalt,rfl,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,?_⟩
  push_cast
  linarith

end NLABrentKungGeneralInverseCall
end

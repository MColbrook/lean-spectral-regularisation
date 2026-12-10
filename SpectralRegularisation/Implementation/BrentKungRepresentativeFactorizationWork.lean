module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeExecutionWork
public import SpectralRegularisation.Implementation.BrentKungRepresentativeAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeFactorization
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram NLABrentKungRepresentativeSetup NLABrentKungRepresentativeExecution
 NLABrentKungTraceFunctional NLABrentKungRepresentativeAlgebra

/-- Conditional on a genuine Bezout divisibility relation for the supplied
ordinary second operand, every stored coefficient belongs to the rational
root-value product. The separate inverse frontend must derive that relation. -/
theorem representativeProgram_rational_product (backend : UniformBackend) (radix NP NQ e a b m B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (f inverse v M : Polynomial ℂ) (hf : f.degree<(NP : WithBot ℕ)) (hInverseSupport : inverse.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e) (hInverse : M ∣ v*inverse-1)
 (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NQ e a b m B s)
 (hFWords : ∀ i<NP,readComplex s.memory a i=f.coeff i)
 (hInverseWords : ∀ i<NQ,readComplex s.memory b i=inverse.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ roots : Fin e → ℂ, M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
 ∃ ticks final,execute (representativeProgram backend radix) ticks s=some final ∧
   Halted (representativeProgram backend radix) final ∧ final.pc=address backend radix 4 ∧
   (ticks:ℝ)≤representativeClock backend radix NP NQ e ∧ final.indices 0=e+1 ∧
   final.indices 16=outputBase backend radix NP NQ e B ∧
   final.indices 17=workspaceEnd backend radix NP NQ e B ∧
   (∀ i<e+1,readComplex final.memory (outputBase backend radix NP NQ e B) i=
     (rootPolynomial (fun j => f.eval (roots j)/v.eval (roots j))).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd backend radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,25200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨roots,hRoots⟩ := NLARootConfiguration.exists_monic_root_factorization M hM hDegree
 have hFactor : M=rootPolynomial roots := hRoots
 obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   representativeProgram_correct backend radix NP NQ e a b m B hk he hA hB hModulus
     f inverse M hf hInverseSupport hM hDegree s hpc hInputs hFWords hInverseWords hMWords
 refine ⟨roots,hFactor,?_,ticks,final,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,?_,hMemory,hIndices,hReals⟩
 · intro j
   apply denominator_nonzero M v inverse hInverse
   rw [hFactor]
   exact rootPolynomial_isRoot roots j
 · simpa only [characteristic_rational_values roots M f v inverse hFactor hInverse] using hWords

end NLABrentKungRepresentativeFactorization

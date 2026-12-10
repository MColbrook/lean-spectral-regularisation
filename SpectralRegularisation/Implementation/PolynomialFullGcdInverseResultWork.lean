module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicCallerWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdInverseAlgebraWork

@[expose] public section

/-! The stored, actually computed normalized Bezout row is a modular inverse.
Its output uses the derived ordinary padded row count2(N+M); an additional
executed remainder crop, not the pure algebraic crop, is a separate client. -/
noncomputable section
namespace NLAPolynomialFullGcdInverseResult
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale NLAPolynomialFullGcdMonicRoot
open NLAPolynomialFullGcdInverseAlgebra

theorem monicGcdProgram_inverse_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f≠0) (hOrder : g.natDegree ≤ f.natDegree) (hCoprime : IsCoprime f g)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG) (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let T:=partialTransform 0 f g
    let Bpoly:=scaledPolynomial T.b (act T f g).1.leadingCoeff
    ∃ ticks final,execute (monicGcdProgram power) ticks initial=some final ∧ Halted (monicGcdProgram power) final ∧
      final.indices 0=1 ∧ final.indices 17=2*(N+M) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      Bpoly.degree < (final.indices 17 : WithBot ℕ) ∧ f∣g*Bpoly-1 ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) := by
  dsimp only
  obtain ⟨ticks,result,he,hh,count,degree,cap,cG,cA,cB,sA,sB,bez,lA,lB,lEnd,before,weight,mem,ix,reg⟩:=
    monicGcdProgram_correct power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder
      initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  refine ⟨ticks,result,he,hh,?_,cap,cB,sB,(computed_inverse f g hNonzero hCoprime).1,mem,ix,reg⟩
  simpa only [coprime_gcd_eq_one f g hNonzero hCoprime,Polynomial.natDegree_one,zero_add] using count

end NLAPolynomialFullGcdInverseResult
end

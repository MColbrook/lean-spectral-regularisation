module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontRangesWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontRateWork

@[expose] public section

/-! Transfers retained output bounds to the already proved fast raw clock
using uniqueness of halted executions. The actual program is unchanged and
is executed once; no duplicate numerical proof or extra runtime call. -/

noncomputable section
namespace NLAPolynomialHalfGcdRawFrontFastRanges
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdRawFrontProgram NLAPolynomialHalfGcdRawFrontExecution
open NLAPolynomialHalfGcdRawFrontRate NLAPolynomialHalfGcdProductGrowth

theorem frontend_fast_ranges_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,NLAPolynomialDegree.readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,NLAPolynomialDegree.readComplex initial.memory sourceG i = g.coeff i) :
    ∃ ticks final,execute (frontendProgram (2^power)) ticks initial = some final ∧
      Halted (frontendProgram (2^power)) final ∧ FrontOutput power N M arena f g initial final ∧
      arena ≤ final.indices 15 ∧ final.indices 15+8*final.indices 0 ≤ final.indices 17 ∧
      (ticks:ℝ) ≤ rawRateConstant power*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power := by
  obtain ⟨tr,r,er,hr,_,lower,upper,_⟩ := NLAPolynomialHalfGcdRawFrontRanges.frontend_ranges_correct
    power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder initial hpc hN hM hF hG hA
    hFBefore hGBefore hFWords hGWords
  obtain ⟨tf,v,ev,hv,out,cost⟩ := frontend_fast_correct power N M sourceF sourceG arena hPower f g hf hg
    hNonzero hOrder initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  obtain ⟨_,states⟩ := execute_halted_trace_unique (frontendProgram (2^power)) initial r v tr tf er ev hr hv
  exact ⟨tf,v,ev,hv,out,states ▸ lower,states ▸ upper,cost⟩

end NLAPolynomialHalfGcdRawFrontFastRanges
end

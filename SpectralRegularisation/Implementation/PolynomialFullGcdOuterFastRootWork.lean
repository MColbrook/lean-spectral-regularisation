module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterTimedRootWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterRateWork

@[expose] public section

/-! Uniform charged bound for the same fixed raw outer-GCD code. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterFastRoot
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdOuterControl
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

theorem rootProgram_with_rate (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let T:=partialTransform 0 f g
    let C:=(act T f g).1
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ Halted (rootProgram power) final ∧
      final.indices 0=C.natDegree+1 ∧ final.indices 1=0 ∧ final.indices 17=2*(N+M) ∧ C≠0 ∧
      (∀ i < C.natDegree+1,readComplex final.memory (final.indices 15) i=C.coeff i) ∧
      TransformWords final.memory (final.indices 16) (final.indices 17) T ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry T r).degree < (final.indices 17 : WithBot ℕ)) ∧
      final.indices 15+2*final.indices 0 ≤ final.indices 16 ∧
      final.indices 16+8*final.indices 17 ≤ final.indices 18 ∧ arena+8 ≤ final.indices 18 ∧
      word final 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g ∧
      (∀ x, x < arena ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks:ℝ) ≤ NLAPolynomialFullGcdOuterRate.clockConstant power*((Nat.clog 2 (2*(N+M)+1):ℝ)+1)^3*
        ((2*(N+M):ℕ):ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent power+53  := by
  dsimp only
  obtain ⟨tr,u,er,sr,un,u1,ucap,hC,cWords,tWords,tDeg,cSep,tEnd,frontPos,weight,mem,ix,reg,cost⟩:=
    NLAPolynomialFullGcdOuterTimedRoot.rootProgram_correct power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder
      initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  refine ⟨tr,u,er,sr,un,u1,ucap,hC,cWords,tWords,tDeg,cSep,tEnd,frontPos,weight,mem,ix,reg,?_⟩
  have hCount : f.natDegree+1 ≤ N+M := by
    have deg:=hf
    rw [Polynomial.degree_eq_natDegree hNonzero] at deg
    have bound : f.natDegree < N := WithBot.coe_lt_coe.mp deg
    omega
  have bound:=NLAPolynomialFullGcdOuterRate.rounds_budget_bound power (N+M) f g hNonzero hOrder hCount
  linarith only [cost,bound]

end NLAPolynomialFullGcdOuterFastRoot
end

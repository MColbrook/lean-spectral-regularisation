module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeAlgebraWork
public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeCostWork

@[expose] public section

noncomputable section
set_option maxRecDepth 32768
namespace NLABrentKungInverseRepresentativeGcdCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeAlgebra
  NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale NLABrentKungInverseRepresentativeCost

/-- The inverse row is produced by the actual ordinary GCD code. Its
congruence is derived from genuine coprimality, with no input inverse table. -/
theorem gcd_trace (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power e m reducedBase arena : ℕ) (hPower : 0 < power)
    (M v : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (s : MachineState) (hpc : s.pc=address backend power 3)
    (hN : s.indices 2000=e+1) (hCount : s.indices 2001=e)
    (hMBase : s.indices 2002=m) (hRBase : s.indices 2003=reducedBase)
    (hArena : s.indices 2004=arena)
    (hMBefore : m+2*(e+1) ≤ arena) (hRBefore : reducedBase+2*e ≤ arena)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i)
    (hRWords : ∀ i < e,readComplex s.memory reducedBase i=(v%M).coeff i) :
    let T:=partialTransform 0 M (v%M)
    let Bpoly:=scaledPolynomial T.b (act T M (v%M)).1.leadingCoeff
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 4 ∧ final.indices 17=2*((e+1)+e) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      Bpoly.degree < (final.indices 17 : WithBot ℕ) ∧ M∣v*Bpoly-1 ∧
      final.indices 19=final.indices 15+4*final.indices 17 ∧
      final.indices 19+2*final.indices 17=final.indices 18 ∧ arena ≤ final.indices 15 ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ gcdClock power e+1 := by
  obtain ⟨ticks,result,hr,hh,h0,h1,hcap,hG,hA,hB,hAd,hBd,hBezout,hAP,hBP,hEnd,hLower,
      hWeight,hMem,hIndices,hReals,hClock⟩:=
    NLAPolynomialFullGcdMonicFastRoot.monicGcdProgram_with_rate power (e+1) e m reducedBase arena hPower
      M (v%M) (modulus_support e M hM hDegree) (remainder_support e M v hM hDegree)
      hM.ne_zero (remainder_order e M v hM hDegree) {s with pc:=0} rfl
      hN hCount hMBase hRBase hArena hMBefore hRBefore hMWords hRWords
  have hOne:=NLAPolynomialFullGcdInverseAlgebra.coprime_gcd_eq_one M (v%M) hM.ne_zero
    (reduced_coprime M v hCoprime)
  have hRelation:=NLAPolynomialFullGcdInverseAlgebra.inverse_of_bezout M (v%M)
    (scaledPolynomial (partialTransform 0 M (v%M)).a
      (act (partialTransform 0 M (v%M)) M (v%M)).1.leadingCoeff)
    (scaledPolynomial (partialTransform 0 M (v%M)).b
      (act (partialTransform 0 M (v%M)) M (v%M)).1.leadingCoeff)
    (by simpa only [hOne] using hBezout)
  refine ⟨ticks+1,callResult backend power 3 4 result,
    execute_call backend power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
      (by decide) rfl s result hpc ticks hr hh,rfl,hcap,hB,hBd,
      lift_inverse M v _ hRelation,hBP,?_,hLower,hMem,hIndices,hReals,?_⟩
  · change result.indices 19+2*result.indices 17=result.indices 18
    rw [hBP,hEnd]
    omega
  · have hBound : (ticks : ℝ) ≤ gcdClock power e := hClock
    push_cast
    linarith

end NLABrentKungInverseRepresentativeGcdCall
end

module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicRootWork

@[expose] public section

/-! Actual arbitrary-caller form of the ordinary normalized gcd/Bezout root.
The fetched stop is not executed; no extra return transition is inferred. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale NLAPolynomialFullGcdMonicRoot

theorem monicGcdProgram_in_caller (before after : Program) (stop : Instruction) (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f≠0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=before.length)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG) (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    let T:=partialTransform 0 f g
    let c:=(act T f g).1.leadingCoeff
    ∃ ticks final,execute (embedProgram before (monicGcdProgram power) after stop) ticks initial=some final ∧ (embedProgram before (monicGcdProgram power) after stop)[final.pc]?=some stop ∧
      final.indices 0=(gcd f g).natDegree+1 ∧ final.indices 1=(gcd f g).natDegree ∧
      final.indices 17=2*(N+M) ∧
      (∀ i < final.indices 0,readComplex final.memory (final.indices 15) i=(gcd f g).coeff i) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 16) i=(scaledPolynomial T.a c).coeff i) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=(scaledPolynomial T.b c).coeff i) ∧
      (scaledPolynomial T.a c).degree < (final.indices 17 : WithBot ℕ) ∧
      (scaledPolynomial T.b c).degree < (final.indices 17 : WithBot ℕ) ∧
      scaledPolynomial T.a c*f+scaledPolynomial T.b c*g=gcd f g ∧
      final.indices 16=final.indices 15+2*final.indices 17 ∧
      final.indices 19=final.indices 15+4*final.indices 17 ∧
      final.indices 18=final.indices 15+6*final.indices 17 ∧ arena ≤ final.indices 15 ∧
      NLAResultantScalarFactorMachine.word final 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i)  := by
  dsimp only
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,result,he,hh,rest⟩:=monicGcdProgram_correct power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder
    start rfl hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have relocated : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have call:=embedProgram_execute before (monicGcdProgram power) after stop ticks start result he
  rw [relocated] at call
  exact ⟨ticks,relocateState before.length result,call,
    embedProgram_halt_target before (monicGcdProgram power) after stop result hh,rest⟩

end NLAPolynomialFullGcdMonicCaller
end

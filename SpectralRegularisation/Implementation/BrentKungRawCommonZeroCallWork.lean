module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawCommonZeroProgram NLABrentKungCommonZeroAlgebra NLABrentKungCommonZeroExecution

theorem common_trace (power NF e fbase dbase B : ℕ) (hPower : 0 < power)
    (f D : Polynomial ℂ) (hf : f.degree < (NF : WithBot ℕ))
    (hD : D.Monic) (hDegree : D.natDegree=e)
    (hFBefore : fbase+2*NF ≤ B) (hDBefore : dbase+2*(e+1) ≤ B)
    (initial : MachineState) (hpc : initial.pc=address power 3) (hInput : NLABrentKungCommonZeroSetup.Inputs NF e fbase dbase B initial)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i)
    (hDWords : ∀ i < e+1,readComplex initial.memory dbase i=D.coeff i) :
    ∃ ticks final,execute (rawCommonZeroProgram power) ticks initial=some final ∧
      final.pc=address power 4 ∧
      final.indices 28090=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 28090=1 ↔ ∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      (final.indices 28090=0 ↔ ¬∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      final.indices 0=(commonGcd D f).natDegree+1 ∧
      (commonGcd D f).Monic ∧
      (∀ i < (commonGcd D f).natDegree+1,
        readComplex final.memory (final.indices 15) i=(commonGcd D f).coeff i) ∧
      B ≤ final.indices 15 ∧
      final.indices 15+2*((commonGcd D f).natDegree+1) ≤ final.indices 18 ∧
      (∀ x,x < B ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,28200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ commonClock power NF e+1 := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hFlag,hYes,hNo,hCount,hMonic,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungCommonZeroExecution.commonZeroProgram_correct power NF e fbase dbase B hPower
      f D hf hD hDegree hFBefore hDBefore {initial with pc:=0} rfl
      ⟨hInput.numerator_count,hInput.numerator,hInput.degree,hInput.divisor,hInput.arena⟩ hFWords hDWords
  refine ⟨ticks+1,callResult power 3 4 result,
    execute_call power 3 4 (NLABrentKungCommonZeroProgram.commonZeroProgram power)
      (by decide) rfl initial result hpc ticks hRun hHalt,rfl,
    hFlag,hYes,hNo,hCount,hMonic,hWords,hBase,hSpan,hMemory,hIndices,hReals,?_⟩
  push_cast
  linarith

end NLABrentKungRawCommonZeroCall
end

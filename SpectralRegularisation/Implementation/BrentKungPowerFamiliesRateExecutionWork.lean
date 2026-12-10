module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialClientRuntime
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesRuntime

/-- The executed rate uses the capacity actually derived by this same code. -/
theorem familiesProgram_with_rate (a e source mbase B : ℕ) (ha : 0<a) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc=0)
    (hE : initial.indices 10000=e) (hSourceInput : initial.indices 10001=source)
    (hMInput : initial.indices 10002=mbase) (hBInput : initial.indices 10003=B)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram (2^a)) ticks initial=some final ∧
      Halted (familiesProgram (2^a)) final ∧ final.pc=address (2^a) 11 ∧ (ticks:ℝ)≤3*clockConstant a*((Nat.clog 2 (e+1):ℝ)+2)*((e+1:ℕ):ℝ)^(exponent a+1/2) ∧
      e<side e*side e ∧ side e*side e≤4*max 1 e ∧
      final.indices 0=e ∧ final.indices 1=side e ∧ final.indices 15=babyBase e B ∧
      final.indices 16=transposeBase e B ∧ final.indices 17=laurentBase e B ∧
      final.indices 18=workBase e B ∧ final.indices 19=workspaceEnd (2^a) e B ∧
      (∀ i<e,∀ a<side e,readComplex final.memory (transposeBase e B) ((side e)*i+a)=
        (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) ∧
      (∀ j<side e,∀ i<e,readComplex final.memory
        (NLABrentKungLaurentTableData.rowBase e (laurentBase e B) j) i=
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j) M).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd (2^a) e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,10052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  have hRadix : 2≤2^a := by
    calc
      2=2^1 := by decide
      _≤2^a := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hStrict,hUpper,hRest⟩ :=
    NLABrentKungPowerFamiliesExecution.familiesProgram_correct (2^a) e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp initial hpc hE hSourceInput hMInput hBInput hPWords hMWords
  have hActual : (ticks:ℝ)≤(familiesClock (2^a) e:ℝ) := by exact_mod_cast hClock
  exact ⟨ticks,final,hRun,hHalt,hPc,hActual.trans (familiesClock_bound a e ha he hUpper),
    hStrict,hUpper,hRest⟩

end NLABrentKungPowerFamiliesRateExecution

module

public import SpectralRegularisation.Implementation.BrentKungTraceRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungTraceCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram NLABrentKungTraceSetup NLABrentKungTraceGeometry NLABrentKungTraceRuntime

/-- This rate uses the strict capacity derived by the actual trace program.
The backend already includes its checked exponent below 119/50. -/
theorem traceProgram_with_rate (backend : UniformBackend) (e source mbase B : ℕ)
    (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (traceProgram backend (2^7)) ticks initial=some final ∧
      Halted (traceProgram backend (2^7)) final ∧ final.pc=address backend (2^7) 5 ∧
      (ticks:ℝ)≤clockConstant backend*((Nat.clog 2 (e+1):ℝ)+2)*
        ((e+1:ℕ):ℝ)^NLABrentKungBlockRuntime.projectionExponent backend ∧
      e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e ∧
      NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e ∧
      final.indices 0=e ∧ final.indices 1=NLABrentKungPowerFamiliesProgram.side e ∧
      final.indices 16=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      final.indices 17=workspaceEnd backend (2^7) e B ∧
      (∀ i≤e,readComplex final.memory (NLABrentKungPowerFamiliesProgram.workBase e B) i=
        NLABrentKungTraceFunctional.traceFunctional M (p^i)) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend (2^7) e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,11052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hStrict,hUpper,hRest⟩ :=
    NLABrentKungTraceExecution.traceProgram_correct backend (2^7) e source mbase B (by decide) he
      hSource hModulus p M hM hDegree hp initial hpc hInput hPWords hMWords
  exact ⟨ticks,final,hRun,hHalt,hPc,hClock.trans (traceClock_bound backend e he hUpper),
    hStrict,hUpper,hRest⟩

end NLABrentKungTraceRateExecution

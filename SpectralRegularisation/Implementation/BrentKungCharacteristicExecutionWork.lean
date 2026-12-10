module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicReverseCallWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLABrentKungCharacteristicExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungCharacteristicArguments
  NLABrentKungCharacteristicGeometry NLABrentKungTraceExponentialAlgebra

/-- The original representative and monic modulus are the only polynomial
tables supplied. Traces, their negative integral, every exponential iteration
and the padded reversal are actual charged subroutine executions. -/
theorem characteristicProgram_correct (backend : UniformBackend) (radix e source mbase B : ℕ)
    (hRadix : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e:WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (characteristicProgram backend radix) ticks initial=some final ∧
      Halted (characteristicProgram backend radix) final ∧ final.pc=address backend radix 12 ∧
      (ticks:ℝ)≤characteristicClock backend radix e ∧ final.indices 0=e+1 ∧
      final.indices 16=integratedBase backend radix e B ∧ final.indices 17=workspaceEnd backend radix e B ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(characteristicFromTraces e M p).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨tt,traced,hTrace,hTracePc,hTraceClock,hTraceInput,hStrict,hUpper,hTraceOut,hTraceEnd,
      hTraces,hTraceP,hTraceM,hmTrace,hiTrace,hrTrace⟩ :=
    NLABrentKungCharacteristicTraceCall.trace_prefix backend radix e source mbase B hRadix he hSource hModulus
      p M hM hDegree hp initial hpc hInput hPWords hMWords
  obtain ⟨ti,integrated,hIntegral,hIntegralPc,hIntegralClock,hIntegralCache,hIntegralN,hIntegralWords,
      hmIntegral,hiIntegral,hrIntegral⟩ :=
    NLABrentKungCharacteristicIntegrationCall.integration_call backend radix e source mbase B he hStrict hUpper
      p M traced hTracePc hTraceInput hTraceOut hTraceEnd hTraces
  obtain ⟨scaled,hScale,hScalePc,hScaleCache,hScaleWords,hmScale,hiScale,hrScale⟩ :=
    NLABrentKungCharacteristicScaleCall.scale_call backend radix e source mbase B p M integrated
      hIntegralPc hIntegralCache hIntegralWords
  obtain ⟨te,exponentiated,hExp,hExpPc,hExpClock,hExpCache,hExpEnd,hExpWords,hExpInputWords,
      hmExp,hiExp,hrExp⟩ :=
    NLABrentKungCharacteristicExpCall.exp_call backend radix e source mbase B hRadix p M scaled
      hScalePc hScaleCache hScaleWords
  obtain ⟨reversed,hReverse,hReversePc,hReverseCache,hReverseEnd,hReverseWords,hmReverse,hiReverse,hrReverse⟩ :=
    NLABrentKungCharacteristicReverseCall.reverse_call backend radix e source mbase B p M exponentiated
      hExpPc hExpCache hExpEnd hExpWords
  let final := prepared backend radix 11 12 returnAssignments reversed
  have hReturn : execute (characteristicProgram backend radix) 5 reversed=some final :=
    setup_execution backend radix 11 12 returnAssignments (by decide) rfl reversed hReversePc
  have hFinalMemory : final.memory=reversed.memory :=
    prepared_memory backend radix 11 12 returnAssignments reversed
  obtain ⟨hN,hOut,hEnd⟩ := return_values backend radix e source mbase B reversed hReverseCache hReverseEnd
  have hFull : execute (characteristicProgram backend radix)
      (tt+ti+(18*(e+1)+15)+te+(11*(e+1)+14)+5) initial=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hTrace,Option.bind_some,
      hIntegral,Option.bind_some,hScale,Option.bind_some,hExp,Option.bind_some,hReverse,Option.bind_some,hReturn]
  obtain ⟨hBInt,hIntRecip,hRecipArena,hArenaEnd⟩ := bases_ordered backend radix e B
  have hFrame (x : ℕ) (hx : x<B ∨ workspaceEnd backend radix e B≤x) : final.memory x=initial.memory x := by
    have hOutsideI : x < integratedBase backend radix e B ∨ reciprocalBase backend radix e B≤x := by omega
    have hOutsideE : x<reciprocalBase backend radix e B ∨ workspaceEnd backend radix e B≤x := by omega
    have hOutsideT : x<B ∨ integratedBase backend radix e B≤x := by omega
    exact (congrFun hFinalMemory x).trans ((hmReverse x hOutsideI).trans ((hmExp x hOutsideE).trans
      ((hmScale x hOutsideI).trans ((hmIntegral x hOutsideI).trans (hmTrace x hOutsideT)))))
  have hRead (base count i : ℕ) (hBefore : base+2*count≤B) (hi : i<count) :
      readComplex final.memory base i=readComplex initial.memory base i := by
    unfold readComplex
    congr 1 <;> apply hFrame <;> left <;> omega
  refine ⟨_,final,hFull,root_halted backend radix final rfl,rfl,?_,hN,hOut,hEnd,?_,?_,?_,hFrame,?_,?_⟩
  · have hIntegralReal : (ti:ℝ)≤((14*e+28:ℕ):ℝ) := by exact_mod_cast hIntegralClock
    have hExpReal : (te:ℝ)≤((NLAPolynomialExpExecution.expClock radix (e+1) (e+1)+8:ℕ):ℝ) := by
      exact_mod_cast hExpClock
    unfold characteristicClock
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hIntegralReal hExpReal ⊢
    linarith only [hTraceClock,hIntegralReal,hExpReal]
  · intro i hi
    rw [hFinalMemory]
    exact hReverseWords i hi
  · intro i hi;exact (hRead source e i hSource hi).trans (hPWords i hi)
  · intro i hi;exact (hRead mbase (e+1) i hModulus hi).trans (hMWords i hi)
  · intro r hr
    exact (prepared_index backend radix 11 12 r returnAssignments reversed
      (by simp [returnAssignments,NLANaturalIndexCode.destination];omega)).trans
      ((hiReverse r hr).trans ((hiExp r hr).trans ((hiScale r hr).trans ((hiIntegral r hr).trans (hiTrace r hr)))))
  · intro r hr
    exact (congrFun (prepared_registers backend radix 11 12 returnAssignments reversed) r).trans
      ((hrReverse r hr).trans ((hrExp r hr).trans ((hrScale r hr).trans ((hrIntegral r hr).trans (hrTrace r hr)))))

end NLABrentKungCharacteristicExecution

module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeCallerWork
public import SpectralRegularisation.Implementation.BrentKungRepresentativeRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungRepresentativeFactorizationWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram NLABrentKungRepresentativeSetup NLABrentKungRepresentativeExecution

theorem representativeProgram_with_rate (backend : UniformBackend) (NP NQ e a b m B : ℕ)
 (he : 0<e) (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NQ e a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (representativeProgram backend (2^7)) ticks s=some final ∧
   Halted (representativeProgram backend (2^7)) final ∧ final.pc=address backend (2^7) 4 ∧
   (ticks:ℝ)≤NLABrentKungRepresentativeRuntime.clockConstant backend*
     ((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)^2*
     ((NP+NQ+(e+1):ℕ):ℝ)^NLABrentKungBlockRuntime.projectionExponent backend ∧
   final.indices 0=e+1 ∧ final.indices 16=outputBase backend (2^7) NP NQ e B ∧
   final.indices 17=workspaceEnd backend (2^7) NP NQ e B ∧
   (∀ i<e+1,readComplex final.memory (outputBase backend (2^7) NP NQ e B) i=
     (NLABrentKungTraceExponentialAlgebra.characteristicFromTraces e M ((p*q)%M)).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd backend (2^7) NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,25200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   representativeProgram_correct backend (2^7) NP NQ e a b m B (by decide) he hA hB hModulus
     p q M hp hq hM hDegree s hpc hInputs hPWords hQWords hMWords
 exact ⟨ticks,final,hRun,hHalt,hPc,hClock.trans (NLABrentKungRepresentativeRuntime.representativeClock_bound backend NP NQ e he),
   hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩

end NLABrentKungRepresentativeRateExecution

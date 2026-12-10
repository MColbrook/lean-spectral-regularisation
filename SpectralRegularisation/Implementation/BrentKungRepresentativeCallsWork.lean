module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram

theorem product_trace (backend : UniformBackend) (radix e NP NQ a b m B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address backend radix 1)
 (hInputs : NLABrentKungRawModularProductData.Inputs e NP NQ a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (representativeProgram backend radix) ticks s=some final ∧
   final.pc=address backend radix 2 ∧
   final.indices 16=B ∧ final.indices 17=NLABrentKungRawModularProductGeometry.workspaceEnd radix NP NQ e B ∧
   (∀ i<e,readComplex final.memory B i=((p*q)%M).coeff i) ∧
   (∀ x,(x<B ∨ NLABrentKungRawModularProductGeometry.workspaceEnd radix NP NQ e B≤x) →
     final.memory x=s.memory x) ∧
   (∀ r,24200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLABrentKungRawModularProductExecution.rawClock radix NP NQ e+1 := by
 have hInitialInputs : NLABrentKungRawModularProductData.Inputs e NP NQ a b m B {s with pc := 0} :=
   ⟨hInputs.degreeValue,hInputs.leftCount,hInputs.rightCount,hInputs.leftSource,
     hInputs.rightSource,hInputs.modulusSource,hInputs.arena⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   NLABrentKungRawModularProductExecution.rawProductProgram_correct radix e NP NQ a b m B hk he
     hA hB hModulus p q M hp hq hM hDegree {s with pc := 0} rfl hInitialInputs hPWords hQWords hMWords
 exact ⟨ticks+1,callResult backend radix 1 2 result,
   execute_call backend radix 1 2 (NLABrentKungRawModularProductProgram.rawProductProgram radix)
     (by decide) rfl s result hpc ticks hRun hHalt,rfl,hPointer,hEnd,hWords,hMemory,hIndices,hReals,by omega⟩

theorem characteristic_trace (backend : UniformBackend) (radix e source mbase B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
 (s : MachineState) (hpc : s.pc=address backend radix 3)
 (hInput : NLABrentKungCharacteristicSetup.Inputs e source mbase B s)
 (hPWords : ∀ i<e,readComplex s.memory source i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (representativeProgram backend radix) ticks s=some final ∧
   final.pc=address backend radix 4 ∧ final.indices 0=e+1 ∧
   final.indices 16=NLABrentKungCharacteristicSetup.integratedBase backend radix e B ∧
   final.indices 17=NLABrentKungCharacteristicSetup.workspaceEnd backend radix e B ∧
   (∀ i<e+1,readComplex final.memory (NLABrentKungCharacteristicSetup.integratedBase backend radix e B) i=
     (NLABrentKungTraceExponentialAlgebra.characteristicFromTraces e M p).coeff i) ∧
   (∀ x,(x<B ∨ NLABrentKungCharacteristicSetup.workspaceEnd backend radix e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,12052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   (ticks:ℝ)≤NLABrentKungCharacteristicProgram.characteristicClock backend radix e+1 := by
 have hInitialInput : NLABrentKungCharacteristicSetup.Inputs e source mbase B {s with pc := 0} :=
   ⟨hInput.degree,hInput.sourceBase,hInput.modulusBase,hInput.workspace⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hSourceWords,hModWords,hMemory,hIndices,hReals⟩ :=
   NLABrentKungCharacteristicExecution.characteristicProgram_correct backend radix e source mbase B hk he
     hSource hModulus p M hM hDegree hp {s with pc := 0} rfl hInitialInput hPWords hMWords
 refine ⟨ticks+1,callResult backend radix 3 4 result,
   execute_call backend radix 3 4 (NLABrentKungCharacteristicProgram.characteristicProgram backend radix)
     (by decide) rfl s result hpc ticks hRun hHalt,rfl,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals,?_⟩
 rw [Nat.cast_add,Nat.cast_one]
 linarith only [hClock]

end NLABrentKungRepresentativeCalls

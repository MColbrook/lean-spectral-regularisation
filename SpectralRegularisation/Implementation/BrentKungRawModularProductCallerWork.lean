module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductGeometry
 NLABrentKungRawModularProductData NLABrentKungRawModularProductExecution

theorem rawProductProgram_length (radix : ℕ) : (rawProductProgram radix).length=address radix 8+1 := by
 rw [root_split radix 8 (by decide)]
 have hAfter : afterBlocks radix 8=[] := rfl
 rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 8 (by decide)]
 rfl

theorem rawProductProgram_in_caller (before after : Program) (stop : Instruction)
 (radix e NP NQ a b m B : ℕ) (hk : 2≤radix) (he : 0<e)
 (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=before.length) (hInputs : Inputs e NP NQ a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (embedProgram before (rawProductProgram radix) after stop) ticks s=some final ∧
   (embedProgram before (rawProductProgram radix) after stop)[final.pc]?=some stop ∧
   final.pc=before.length+address radix 8 ∧ ticks≤rawClock radix NP NQ e ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix NP NQ e B ∧
   (∀ i<e,readComplex final.memory B i=((p*q)%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,24200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 let initial : MachineState := {s with pc := 0}
 have hInitialInputs : Inputs e NP NQ a b m B initial :=
   ⟨hInputs.degreeValue,hInputs.leftCount,hInputs.rightCount,hInputs.leftSource,
     hInputs.rightSource,hInputs.modulusSource,hInputs.arena⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   rawProductProgram_correct radix e NP NQ a b m B hk he hA hB hModulus p q M hp hq hM hDegree
     initial rfl hInitialInputs hPWords hQWords hMWords
 have hStart : relocateState before.length initial=s := by
   change {s with pc := before.length+0}=s
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute before (rawProductProgram radix) after stop ticks initial result hRun
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (rawProductProgram radix) after stop result hHalt,
   by change before.length+result.pc=before.length+address radix 8;rw [hPc],
   hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩

end NLABrentKungRawModularProductCaller

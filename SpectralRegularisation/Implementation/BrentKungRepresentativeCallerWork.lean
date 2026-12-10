module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram NLABrentKungRepresentativeSetup NLABrentKungRepresentativeExecution

theorem representativeProgram_length (backend : UniformBackend) (radix : ℕ) :
 (representativeProgram backend radix).length=address backend radix 4+1 := by
 rw [root_split backend radix 4 (by decide)]
 have hAfter : afterBlocks backend radix 4=[] := rfl
 rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length backend radix 4 (by decide)]
 rfl

theorem representativeProgram_in_caller (before after : Program) (stop : Instruction)
 (backend : UniformBackend) (radix NP NQ e a b m B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hA : a+2*NP≤B) (hB : b+2*NQ≤B) (hModulus : m+2*(e+1)≤B)
 (p q M : Polynomial ℂ) (hp : p.degree<(NP : WithBot ℕ)) (hq : q.degree<(NQ : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=before.length) (hInputs : Inputs NP NQ e a b m B s)
 (hPWords : ∀ i<NP,readComplex s.memory a i=p.coeff i)
 (hQWords : ∀ i<NQ,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (embedProgram before (representativeProgram backend radix) after stop) ticks s=some final ∧
   (embedProgram before (representativeProgram backend radix) after stop)[final.pc]?=some stop ∧
   final.pc=before.length+address backend radix 4 ∧
   (ticks:ℝ)≤representativeClock backend radix NP NQ e ∧ final.indices 0=e+1 ∧
   final.indices 16=outputBase backend radix NP NQ e B ∧
   final.indices 17=workspaceEnd backend radix NP NQ e B ∧
   (∀ i<e+1,readComplex final.memory (outputBase backend radix NP NQ e B) i=
     (NLABrentKungTraceExponentialAlgebra.characteristicFromTraces e M ((p*q)%M)).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd backend radix NP NQ e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,25200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 let initial : MachineState := {s with pc := 0}
 have hInitialInputs : Inputs NP NQ e a b m B initial :=
   ⟨hInputs.leftCount,hInputs.rightCount,hInputs.degreeValue,hInputs.leftBase,
     hInputs.rightBase,hInputs.modulusBase,hInputs.workspace⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   representativeProgram_correct backend radix NP NQ e a b m B hk he hA hB hModulus
     p q M hp hq hM hDegree initial rfl hInitialInputs hPWords hQWords hMWords
 have hStart : relocateState before.length initial=s := by
   change {s with pc := before.length+0}=s
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute before (representativeProgram backend radix) after stop ticks initial result hRun
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (representativeProgram backend radix) after stop result hHalt,
   by change before.length+result.pc=before.length+address backend radix 4;rw [hPc],
   hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩

end NLABrentKungRepresentativeCaller

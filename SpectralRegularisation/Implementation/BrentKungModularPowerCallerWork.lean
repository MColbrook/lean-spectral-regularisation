module

public import SpectralRegularisation.Implementation.BrentKungModularPowerExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerData
 NLABrentKungModularPowerExecution NLABrentKungModularPowerClock

theorem powerProgram_length (radix : ℕ) : (powerProgram radix).length=address radix 20+1 := by
 rw [root_split radix 20 (by decide)]
 have hAfter : afterBlocks radix 20=[] := rfl
 rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 20 (by decide)]
 rfl

theorem powerProgram_in_caller (before after : Program) (stop : Instruction)
 (radix e exponent pbase mbase B : ℕ)
 (hk : 2≤radix) (he : 0<e) (hSource : pbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
 (p M : Polynomial ℂ) (hp : p.degree < (e : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs e exponent pbase mbase B s)
 (hPWords : ∀ i<e,readComplex s.memory pbase i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (embedProgram before (powerProgram radix) after stop) ticks s=some final ∧
   (embedProgram before (powerProgram radix) after stop)[final.pc]?=some stop ∧
   final.pc=before.length+address radix 20 ∧ ticks≤powerClock radix e exponent ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix e B ∧
   (∀ i<e,readComplex final.memory B i=(p^exponent%M).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
   (∀ r,22052≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) := by
 let initial : MachineState := {s with pc := 0}
 have hInitialInput : Inputs e exponent pbase mbase B initial :=
   ⟨hInput.degree,hInput.exponentValue,hInput.source,hInput.modulus,hInput.arena⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   powerProgram_correct radix e exponent pbase mbase B hk he hSource hModulus p M hp hM hDegree
     initial rfl hInitialInput hPWords hMWords
 have hStart : relocateState before.length initial=s := by
   change {s with pc := before.length+0}=s
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute before (powerProgram radix) after stop ticks initial result hRun
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (powerProgram radix) after stop result hHalt,
   by change before.length+result.pc=before.length+address radix 20;rw [hPc],
   hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩

end NLABrentKungModularPowerCaller

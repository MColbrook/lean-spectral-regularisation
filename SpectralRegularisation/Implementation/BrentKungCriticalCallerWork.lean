module

public import SpectralRegularisation.Implementation.BrentKungCriticalExecutionWork

@[expose] public section
noncomputable section
namespace NLABrentKungCriticalCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup NLABrentKungCriticalExecution

theorem criticalProgram_in_caller (before after : Program) (stop : Instruction)
 (radix NF NV fsrc vsrc B : ℕ) (hk : 2≤radix)
 (f v : Polynomial ℂ) (hf : f.degree<(NF : WithBot ℕ)) (hv : v.degree<(NV : WithBot ℕ))
 (hFB : fsrc+2*NF≤B) (hVB : vsrc+2*NV≤B)
 (initial : MachineState) (hpc : initial.pc=before.length) (hInputs : Inputs NF NV fsrc vsrc B initial)
 (hFW : ∀ i<NF,readComplex initial.memory fsrc i=f.coeff i)
 (hVW : ∀ i<NV,readComplex initial.memory vsrc i=v.coeff i) :
 ∃ ticks final,execute (embedProgram before (criticalProgram radix) after stop) ticks initial=some final ∧
 (embedProgram before (criticalProgram radix) after stop)[final.pc]?=some stop ∧
 final.pc=before.length+address radix 18 ∧ ticks≤criticalClock radix NF NV ∧
 final.indices 0=2*capacity NF NV-1 ∧ 0<final.indices 0 ∧
 final.indices 16=outputBase NF NV B ∧ final.indices 17=workspaceEnd radix NF NV B ∧
 (∀ i<2*capacity NF NV-1,readComplex final.memory (outputBase NF NV B) i=
   (f.derivative*v-f*v.derivative).coeff i) ∧
 (f.derivative*v-f*v.derivative).degree<((2*capacity NF NV-1 : ℕ) : WithBot ℕ) ∧
 (∀ i<NF,readComplex final.memory fsrc i=f.coeff i) ∧
 (∀ i<NV,readComplex final.memory vsrc i=v.coeff i) ∧
 (∀ x,x<B ∨ workspaceEnd radix NF NV B≤x → final.memory x=initial.memory x) ∧
 (∀ r,31200≤r → final.indices r=initial.indices r) ∧
 (∀ r,32≤r → final.registers r=initial.registers r) := by
 obtain ⟨ticks,result,he,hh,hp,ht,hn,hpos,ho,hend,hw,hd,hfword,hvword,hm,hi,hr⟩:=
   criticalProgram_correct radix NF NV fsrc vsrc B hk f v hf hv hFB hVB {initial with pc:=0} rfl
     ⟨hInputs.fcount,hInputs.vcount,hInputs.fsource,hInputs.vsource,hInputs.arena⟩ hFW hVW
 have hStart : relocateState before.length {initial with pc:=0}=initial := by
   change {initial with pc:=before.length+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace:=embedProgram_execute before (criticalProgram radix) after stop ticks {initial with pc:=0} result he
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (criticalProgram radix) after stop result hh,
   by change before.length+result.pc=before.length+address radix 18;rw [hp],
   ht,hn,hpos,ho,hend,hw,hd,hfword,hvword,hm,hi,hr⟩

end NLABrentKungCriticalCaller

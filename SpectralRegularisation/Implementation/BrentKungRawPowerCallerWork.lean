module

public import SpectralRegularisation.Implementation.BrentKungRawPowerExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawPowerProgram NLABrentKungRawPowerGeometry NLABrentKungRawPowerData
 NLABrentKungRawPowerSuffix NLABrentKungRawPowerExecution

theorem rawPowerProgram_length (radix : ℕ) : (rawPowerProgram radix).length=address radix 11+1 := by
 rw [root_split radix 11 (by decide)]
 have hAfter : afterBlocks radix 11=[] := rfl
 rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 11 (by decide)]
 rfl

theorem rawPowerProgram_in_caller (before after : Program) (stop : Instruction) (radix NW NV wbase vbase B : ℕ) (hk : 2≤radix)
 (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
 (hVSupport : v.degree < (NV : WithBot ℕ))
 (hWBefore : wbase+2*NW≤B) (hVBefore : vbase+2*NV≤B)
 (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs NW NV wbase vbase B s)
 (hWWords : ∀ i<NW,readComplex s.memory wbase i=W.coeff i)
 (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i) :
 ∃ ticks final,execute (embedProgram before (rawPowerProgram radix) after stop) ticks s=some final ∧
   (embedProgram before (rawPowerProgram radix) after stop)[final.pc]?=some stop ∧ final.pc=before.length+address radix 11 ∧
   final.indices 0=W.natDegree ∧ final.indices 16=powerArena radix NW NV W.natDegree B ∧
   final.indices 17=workspaceEnd radix NW NV W.natDegree B ∧
   final.indices 18=B ∧ final.indices 19=W.natDegree+1 ∧
   (normalizedModulus W).Monic ∧ (normalizedModulus W).natDegree=W.natDegree ∧
   (∀ i<W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
   (∀ i<W.natDegree,readComplex final.memory (powerArena radix NW NV W.natDegree B) i=
     (v^(W.natDegree+1)%normalizedModulus W).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix NW NV W.natDegree B≤x) → final.memory x=s.memory x) ∧
   (∀ r,23200≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤42*NW+55+suffixClock radix NV W.natDegree  := by
 let initial : MachineState := {s with pc := 0}
 have hInitialInput : Inputs NW NV wbase vbase B initial :=
   ⟨hInput.modulusCount,hInput.baseCount,hInput.modulusSource,hInput.baseSource,hInput.arena⟩
 obtain ⟨ticks,result,hRun,hHalt,hPc,hN,hBase,hEnd,hMB,hMq,hMonic,hDegree,hModWords,hWords,hMemory,hIndices,hReals,hClock⟩ :=
   rawPowerProgram_correct radix NW NV wbase vbase B hk W v hW hWSupport hVSupport hWBefore hVBefore
     initial rfl hInitialInput hWWords hVWords
 have hStart : relocateState before.length initial=s := by
   change {s with pc := before.length+0}=s
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute before (rawPowerProgram radix) after stop ticks initial result hRun
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (rawPowerProgram radix) after stop result hHalt,
   by change before.length+result.pc=before.length+address radix 11;rw [hPc],
   hN,hBase,hEnd,hMB,hMq,hMonic,hDegree,hModWords,hWords,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungRawPowerCaller

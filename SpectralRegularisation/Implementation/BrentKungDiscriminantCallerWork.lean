module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantExecutionWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup

theorem discriminantProgram_length (backend : UniformBackend) (power : ℕ) :
 (discriminantProgram backend power).length=address backend power 20+1 := by
 rw [root_split backend power 20 (by decide)]
 have hAfter : afterBlocks backend power 20=[]:=rfl
 rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length backend power 20 (by decide)]
 rfl

/-- The arbitrary caller fetches its supplied stop without executing it.
The complete raw-input semantics and the same derived clock are preserved. -/
theorem discriminantProgram_in_caller (before after : Program) (stop : Instruction)
 (backend : UniformBackend) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=before.length) (inputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPWords : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQWords : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ (g : Polynomial ℂ) (c : ℂ) (ticks : ℕ) (final : MachineState),c≠0 ∧
 (∀ t,(p-C t*q).discr=c*g.eval t) ∧
 execute (embedProgram before (discriminantProgram backend 7) after stop) ticks initial=some final ∧
 (embedProgram before (discriminantProgram backend 7) after stop)[final.pc]?=some stop ∧
 final.pc=before.length+address backend 7 20 ∧
 0<final.indices 0 ∧ final.indices 0≤4*n+3 ∧
 B≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 g.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
 g.eval 0≠0 ∧ g.natDegree≤2*n-2 ∧
 (∀ x,x<B ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ r,34600≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤NLABrentKungDiscriminantRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n) := by
 let s : MachineState:={initial with pc:=0}
 have hInput : Inputs n psrc qsrc B s:=⟨inputs.degreeValue,inputs.pSource,inputs.qSource,inputs.arena⟩
 obtain ⟨g,c,ticks,result,hc,hIdentity,hRun,hPc,hHalt,hPos,hN,hLower,hSpan,hSupport,hWords,hG0,hSharp,hMem,hI,hR,hClock⟩:=
   NLABrentKungDiscriminantExecution.discriminantProgram_correct backend n psrc qsrc B p q hp hsep hDegree hStrict
     s rfl hInput hPBefore hQBefore hPWords hQWords
 have hStart : relocateState before.length s=initial := by
   change {initial with pc:=before.length+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace:=embedProgram_execute before (discriminantProgram backend 7) after stop ticks s result hRun
 rw [hStart] at hTrace
 exact ⟨g,c,ticks,relocateState before.length result,hc,hIdentity,hTrace,
   embedProgram_halt_target before (discriminantProgram backend 7) after stop result hHalt,
   by change before.length+result.pc=before.length+address backend 7 20;rw [hPc],
   hPos,hN,hLower,hSpan,hSupport,hWords,hG0,hSharp,hMem,hI,hR,hClock⟩

end NLABrentKungDiscriminantCaller

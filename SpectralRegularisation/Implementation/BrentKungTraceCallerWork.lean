module

public import SpectralRegularisation.Implementation.BrentKungTraceExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram NLABrentKungTraceSetup NLABrentKungTraceGeometry NLABrentKungTraceExecution

theorem traceProgram_in_caller (before after : Program) (stop : Instruction) (backend : UniformBackend) (radix e source mbase B : ℕ)
    (hRadix : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (traceProgram backend radix) after stop) ticks initial=some final ∧
      (embedProgram before (traceProgram backend radix) after stop)[final.pc]?=some stop ∧ final.pc=before.length+address backend radix 5 ∧
      (ticks:ℝ)≤traceClock backend radix e ∧
      e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e ∧
      NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e ∧
      final.indices 0=e ∧ final.indices 1=NLABrentKungPowerFamiliesProgram.side e ∧
      final.indices 16=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      final.indices 17=workspaceEnd backend radix e B ∧
      (∀ i≤e,readComplex final.memory (NLABrentKungPowerFamiliesProgram.workBase e B) i=
        NLABrentKungTraceFunctional.traceFunctional M (p^i)) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,11052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hRest⟩ := traceProgram_correct backend radix e source mbase B hRadix he
    hSource hModulus p M hM hDegree hp {initial with pc:=0} rfl
    ⟨hInput.degree,hInput.sourceBase,hInput.modulusBase,hInput.workspace⟩ hPWords hMWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (traceProgram backend radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (traceProgram backend radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLABrentKungTraceCaller

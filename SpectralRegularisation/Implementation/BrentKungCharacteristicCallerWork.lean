module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungTraceExponentialAlgebra

theorem characteristicProgram_in_caller (before after : Program) (stop : Instruction) (backend : UniformBackend) (radix e source mbase B : ℕ)
    (hRadix : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e:WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (characteristicProgram backend radix) after stop) ticks initial=some final ∧
      (embedProgram before (characteristicProgram backend radix) after stop)[final.pc]?=some stop ∧ final.pc=before.length+address backend radix 12 ∧
      (ticks:ℝ)≤characteristicClock backend radix e ∧ final.indices 0=e+1 ∧
      final.indices 16=integratedBase backend radix e B ∧ final.indices 17=workspaceEnd backend radix e B ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(characteristicFromTraces e M p).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hRest⟩ :=
    NLABrentKungCharacteristicExecution.characteristicProgram_correct backend radix e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp {initial with pc:=0} rfl
      ⟨hInput.degree,hInput.sourceBase,hInput.modulusBase,hInput.workspace⟩ hPWords hMWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (characteristicProgram backend radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (characteristicProgram backend radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLABrentKungCharacteristicCaller

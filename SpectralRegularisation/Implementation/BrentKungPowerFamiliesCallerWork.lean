module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesExecution

theorem familiesProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc=before.length)
    (hE : initial.indices 10000=e) (hSourceInput : initial.indices 10001=source)
    (hMInput : initial.indices 10002=mbase) (hBInput : initial.indices 10003=B)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (familiesProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (familiesProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 11 ∧ ticks≤familiesClock radix e ∧
      e<side e*side e ∧ side e*side e≤4*max 1 e ∧
      final.indices 0=e ∧ final.indices 1=side e ∧ final.indices 15=babyBase e B ∧
      final.indices 16=transposeBase e B ∧ final.indices 17=laurentBase e B ∧
      final.indices 18=workBase e B ∧ final.indices 19=workspaceEnd radix e B ∧
      (∀ i<e,∀ a<side e,readComplex final.memory (transposeBase e B) ((side e)*i+a)=
        (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) ∧
      (∀ j<side e,∀ i<e,readComplex final.memory
        (NLABrentKungLaurentTableData.rowBase e (laurentBase e B) j) i=
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) j) M).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,10052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hRest⟩ := familiesProgram_correct radix e source mbase B hRadix he
    hSource hModulus p M hM hDegree hp {initial with pc:=0} rfl hE hSourceInput hMInput hBInput hPWords hMWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (familiesProgram radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (familiesProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLABrentKungPowerFamiliesCaller

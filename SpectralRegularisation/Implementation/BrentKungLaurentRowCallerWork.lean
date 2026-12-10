module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentRowProgram NLABrentKungLaurentRowData NLABrentKungLaurentRowExecution

theorem rowProgram_length (radix : ℕ) : (rowProgram radix).length=address radix 11+1 := by
  rw [root_split radix 11 (by decide)]
  have hAfter : afterBlocks radix 11=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 11 (by decide)]
  rfl

theorem rowProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e qbase mbase dbase inverse P output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hDBefore : dbase+2*e≤B)
    (hInverseBefore : inverse+2*P≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs e qbase mbase dbase inverse P output B s)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i)
    (hDWords : ∀ i<e,readComplex s.memory dbase i=(derivative M).coeff i)
    (hGWords : ∀ i<P,readComplex s.memory inverse i=(inversePolynomial e M).coeff i) :
    ∃ ticks final,execute (embedProgram before (rowProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (rowProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 11 ∧ ticks≤rowClock radix e P ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 17=workspaceEnd radix e P B ∧
      (∀ i<e,readComplex final.memory output i=
        (NLABrentKungLaurentAlgebra.laurentRow e ((derivative M*q)%M) M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) → (x<B ∨ workspaceEnd radix e P B≤x) →
        final.memory x=s.memory x) ∧
      (∀ r,2960≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  have hStartInputs : Inputs e qbase mbase dbase inverse P output B start :=
    hInput.transfer _ _ _ _ _ _ _ _ (fun _ _ => rfl)
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    rowProgram_correct radix e qbase mbase dbase inverse P output B hk he hCapacity
      hQBefore hMBefore hDBefore hInverseBefore hOutputBefore q M hM hDegree hq start rfl
      hStartInputs hQWords hMWords hDWords hGWords
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (rowProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (rowProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩

end NLABrentKungLaurentRowCaller

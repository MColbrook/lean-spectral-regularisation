module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungRawLaurentRowProgram NLABrentKungRawLaurentRowExecution

theorem rawRowProgram_length (radix : ℕ) : (rawRowProgram radix).length=address radix 6+1 := by
  rw [root_split radix 6 (by decide)]
  have hAfter : afterBlocks radix 6=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 6 (by decide)]
  rfl

theorem rawRowProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e qbase mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=before.length) (hE : s.indices 3000=e) (hQ : s.indices 3001=qbase)
    (hModulus : s.indices 3002=mbase) (hOutput : s.indices 3003=output) (hB : s.indices 3004=B)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (rawRowProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (rawRowProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 6 ∧ ticks≤rawRowClock radix e ∧
      final.indices 0=e ∧ final.indices 16=output ∧ final.indices 17=workspaceEnd radix e B ∧
      (∀ i<e,readComplex final.memory output i=
        (NLABrentKungLaurentAlgebra.laurentRow e ((M.derivative*q)%M) M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) → (x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3060≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    rawRowProgram_correct radix e qbase mbase output B hk he hQBefore hMBefore hOutputBefore
      q M hM hDegree hq start rfl hE hQ hModulus hOutput hB hQWords hMWords
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (rawRowProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (rawRowProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩

end NLABrentKungRawLaurentRowCaller

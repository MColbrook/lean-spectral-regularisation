module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableData

theorem raw_row_trace (radix e source mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 3)
    (hE : s.indices 3000=e) (hQ : s.indices 3001=source) (hMBase : s.indices 3002=mbase)
    (hOut : s.indices 3003=output) (hB : s.indices 3004=B)
    (hQWords : ∀ i<e,readComplex s.memory source i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rowTableProgram radix) ticks s=some final ∧ final.pc=address radix 4 ∧
      ticks≤NLABrentKungRawLaurentRowProgram.rawRowClock radix e+1 ∧
      (∀ i<e,readComplex final.memory output i=(rowPolynomial e q M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ NLABrentKungRawLaurentRowArena.arenaEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3060≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLABrentKungRawLaurentRowExecution.rawRowProgram_correct radix e source mbase output B hk he
      hSource hModulus hOutputBefore q M hM hDegree hq {s with pc := 0} rfl
      hE hQ hMBase hOut hB hQWords hMWords
  refine ⟨t+1,callResult radix 3 4 result,
    execute_call radix 3 4 (NLABrentKungRawLaurentRowProgram.rawRowProgram radix)
      (by decide) rfl s result hpc t hRun hHalt,rfl,by omega,hWords,?_,hIndices,hRegisters⟩
  intro x hx hw
  apply hMemory x hx
  rcases hw with h|h
  · exact Or.inl h
  · exact Or.inr ((NLABrentKungRawLaurentRowArena.workspaceEnd_le_arenaEnd radix e B he).trans h)

end NLABrentKungLaurentTableCalls

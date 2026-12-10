module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungRawLaurentRowProgram NLABrentKungRawLaurentRowSetup

theorem preparation_trace (radix e mbase B : ℕ) (hk : 2≤radix)
    (hBefore : mbase+2*(e+1)≤B) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 1)
    (hE : s.indices 2800=e) (hSource : s.indices 2801=mbase) (hB : s.indices 2802=B)
    (hWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rawRowProgram radix) ticks s=some final ∧ final.pc=address radix 2 ∧
      final.indices 0=NLABrentKungLaurentPreparationProgram.capacity e ∧
      final.indices 16=NLABrentKungLaurentPreparationProgram.inverseBase e B ∧
      final.indices 17=derivativeBase radix e B ∧
      (∀ i<NLABrentKungLaurentPreparationProgram.capacity e,
        readComplex final.memory (NLABrentKungLaurentPreparationProgram.inverseBase e B) i=
          (NLABrentKungLaurentRowData.inversePolynomial e M).coeff i) ∧
      (∀ x,(x<B ∨ derivativeBase radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2860≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks≤NLABrentKungLaurentPreparationProgram.preparationClock radix e+1 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hNP,hPositive,hUpper,hP,hN,hInverse,hEnd,
      hG,hPrefix,hReverse,hOriginal,hMemory,hIndices,hRegisters⟩ :=
    NLABrentKungLaurentPreparationExecution.preparationProgram_correct radix e mbase B hk hBefore
      M hM hDegree {s with pc := 0} rfl hE hSource hB hWords
  refine ⟨t+1,callResult radix 1 2 result,
    execute_call radix 1 2 (NLABrentKungLaurentPreparationProgram.preparationProgram radix)
      (by decide) rfl s result hpc t hRun hHalt,rfl,hP,hInverse,hEnd,hG,hMemory,hIndices,hRegisters,by omega⟩

theorem derivative_trace (radix e mbase D : ℕ) (hBefore : mbase+2*(e+1)≤D)
    (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 3)
    (hCount : s.indices 0=e+1) (hSource : s.indices 15=mbase) (hOutput : s.indices 16=D)
    (hWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rawRowProgram radix) ticks s=some final ∧ final.pc=address radix 4 ∧
      (∀ i<e,readComplex final.memory D i=M.derivative.coeff i) ∧
      (∀ x,(x<D ∨ D+2*e≤x) → final.memory x=s.memory x) ∧
      (∀ r,7≤r → final.indices r=s.indices r) ∧
      (∀ r,3≤r → final.registers r=s.registers r) ∧ ticks≤13*e+9 := by
  have hSupport : M.degree<((e+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self e
  obtain ⟨hDSupport,t,result,hRun,hHalt,hPc,hClock,hN,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLAPolynomialDerivativeProgram.derivativeProgram_polynomial_correct (e+1) mbase D M
      hSupport (Or.inl hBefore) {s with pc := 0} rfl hCount hSource hOutput hWords
  refine ⟨t+1,callResult radix 3 4 result,
    execute_call radix 3 4 NLAPolynomialDerivativeMachine.derivativeProgram
      (by decide) rfl s result hpc t hRun hHalt,rfl,?_,?_,hIndices,hRegisters,?_⟩
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState,Nat.add_sub_cancel_right] using hWords
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState,Nat.add_sub_cancel_right] using hMemory
  · simpa only [Nat.add_sub_cancel_right] using Nat.add_le_add_right hClock 1

theorem row_trace (radix e qbase mbase D inverse P output B : ℕ)
    (hk : 2≤radix) (he : 0<e) (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e)
    (hQBefore : qbase+2*e≤B) (hMBefore : mbase+2*(e+1)≤B) (hDBefore : D+2*e≤B)
    (hInverseBefore : inverse+2*P≤B) (hOutputBefore : output+2*e≤B)
    (q M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hq : q.degree<(e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address radix 5)
    (hInput : NLABrentKungLaurentRowData.Inputs e qbase mbase D inverse P output B s)
    (hQWords : ∀ i<e,readComplex s.memory qbase i=q.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i)
    (hDWords : ∀ i<e,readComplex s.memory D i=M.derivative.coeff i)
    (hGWords : ∀ i<P,readComplex s.memory inverse i=
      (NLABrentKungLaurentRowData.inversePolynomial e M).coeff i) :
    ∃ ticks final,execute (rawRowProgram radix) ticks s=some final ∧ final.pc=address radix 6 ∧
      ticks≤NLABrentKungLaurentRowProgram.rowClock radix e P+1 ∧
      final.indices 0=e ∧ final.indices 16=output ∧
      final.indices 17=NLABrentKungLaurentRowProgram.workspaceEnd radix e P B ∧
      (∀ i<e,readComplex final.memory output i=
        (NLABrentKungLaurentAlgebra.laurentRow e ((M.derivative*q)%M) M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ NLABrentKungLaurentRowProgram.workspaceEnd radix e P B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2960≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLABrentKungLaurentRowExecution.rowProgram_correct radix e qbase mbase D inverse P output B
      hk he hCapacity hQBefore hMBefore hDBefore hInverseBefore hOutputBefore
      q M hM hDegree hq {s with pc := 0} rfl
      ⟨hInput.degree,hInput.qSource,hInput.modulus,hInput.derivative,hInput.inverseSource,
        hInput.capacityValue,hInput.outputBase,hInput.workspace⟩ hQWords hMWords hDWords hGWords
  exact ⟨t+1,callResult radix 5 6 result,
    execute_call radix 5 6 (NLABrentKungLaurentRowProgram.rowProgram radix)
      (by decide) rfl s result hpc t hRun hHalt,rfl,by omega,hCount,hBase,hEnd,hWords,hMemory,hIndices,hRegisters⟩

end NLABrentKungRawLaurentRowCalls

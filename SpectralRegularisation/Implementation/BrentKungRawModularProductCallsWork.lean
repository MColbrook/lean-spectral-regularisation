module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductSetupWork
public import SpectralRegularisation.Implementation.BrentKungRawModularProductGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductGeometry

theorem node_trace (radix stage next N e source mbase output W limit : ℕ)
 (hk : 2≤radix) (hb : stage<9)
 (hBlock : block radix stage=call radix stage next (NLAPolynomialRemainderNodeProgram.nodeProgram radix))
 (hPBefore : source+2*N≤W) (hQBefore : mbase+2*(e+1)≤W)
 (hOutBefore : output+2*e≤W)
 (hEnd : NLAPolynomialRemainderNodeCalls.workspaceEnd radix N W e≤limit)
 (p M : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ)) (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix stage)
 (hN : s.indices 2300=N) (hUq : s.indices 2301=e+1) (hP : s.indices 2302=source)
 (hQ : s.indices 2303=mbase) (hW : s.indices 2304=W) (hCapacity : s.indices 2305=e)
 (hOutput : s.indices 2306=output)
 (hPWords : ∀ i<N,readComplex s.memory source i=p.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
 ∃ ticks final,execute (rawProductProgram radix) ticks s=some final ∧ final.pc=address radix next ∧
   (∀ i<e,readComplex final.memory output i=(p%M).coeff i) ∧
   (∀ x,(x<output ∨ output+2*e≤x) → (x<W ∨ limit≤x) → final.memory x=s.memory x) ∧
   (∀ r,2360≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLAPolynomialRemainderNodeCalls.divisionClock radix N (e+1) e+19*e+50 := by
 have hSupport : M.degree<((e+1 : ℕ) : WithBot ℕ) := by
   rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
   exact_mod_cast (show e<e+1 by omega)
 have hBound : M.degree≤(e : WithBot ℕ) := by
   rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hResultCount,hDest,hWords,hMemory,hIndices,hReals⟩ :=
   NLAPolynomialRemainderNode.nodeProgram_correct radix N (e+1) source mbase W e output hk
     hPBefore hQBefore hOutBefore p M hM hp hSupport hBound {s with pc := 0} rfl
     hN hUq hP hQ hW hCapacity hOutput hPWords hMWords
 rw [hDegree] at hClock hMemory
 refine ⟨ticks+1,callResult radix stage next result,
   execute_call radix stage next (NLAPolynomialRemainderNodeProgram.nodeProgram radix)
     hb hBlock s result hpc ticks hRun hHalt,rfl,?_,?_,hIndices,hReals,by omega⟩
 · change ∀ i<e,readComplex result.memory output i=(p%M).coeff i
   simpa only [Polynomial.modByMonic_eq_mod _ hM] using hWords
 · intro x hOut hx
   apply hMemory x hOut
   exact hx.imp id (fun h => hEnd.trans h)

theorem product_trace (radix e a b m output arena : ℕ) (hk : 2≤radix) (he : 0<e)
 (hA : a+2*e≤arena) (hB : b+2*e≤arena) (hMBefore : m+2*(e+1)≤arena)
 (hOutputBefore : output+2*e≤arena)
 (p q M : Polynomial ℂ) (hp : p.degree<(e : WithBot ℕ)) (hq : q.degree<(e : WithBot ℕ))
 (hM : M.Monic) (hDegree : M.natDegree=e)
 (s : MachineState) (hpc : s.pc=address radix 6)
 (hE : s.indices 2500=e) (hAP : s.indices 2501=a) (hBP : s.indices 2502=b)
 (hMP : s.indices 2503=m) (hOP : s.indices 2504=output) (hWP : s.indices 2505=arena)
 (hAWords : ∀ i<e,readComplex s.memory a i=p.coeff i)
 (hBWords : ∀ i<e,readComplex s.memory b i=q.coeff i)
 (hMWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
 ∃ ticks final,execute (rawProductProgram radix) ticks s=some final ∧ final.pc=address radix 7 ∧
   (∀ i<e,readComplex final.memory output i=((p*q)%M).coeff i) ∧
   (∀ x,(x<output ∨ output+2*e≤x) →
     (x<arena ∨ NLABrentKungModularProductProgram.workspaceEnd radix e arena≤x) →
     final.memory x=s.memory x) ∧
   (∀ r,2560≤r → final.indices r=s.indices r) ∧
   (∀ r,32≤r → final.registers r=s.registers r) ∧
   ticks≤NLABrentKungModularProductProgram.productClock radix e+1 := by
 obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
   NLABrentKungModularProductExecution.modularProductProgram_correct radix e a b m output arena
     hk he hA hB hMBefore hOutputBefore p q M hM hDegree hp hq {s with pc := 0} rfl
     hE hAP hBP hMP hOP hWP hAWords hBWords hMWords
 exact ⟨ticks+1,callResult radix 6 7 result,
   execute_call radix 6 7 (NLABrentKungModularProductProgram.modularProductProgram radix)
     (by decide) rfl s result hpc ticks hRun hHalt,rfl,hWords,hMemory,hIndices,hReals,by omega⟩

end NLABrentKungRawModularProductCalls

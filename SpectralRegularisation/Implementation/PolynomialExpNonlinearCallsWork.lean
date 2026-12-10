module

public import SpectralRegularisation.Implementation.PolynomialExpPrimitiveCallsWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpNonlinearCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialExpProgram

theorem logarithm_execution (k d source output B : ℕ) (hk : 2≤k)
    (hSourceBefore : source+2*(2^d)≤B) (hOutputBefore : output+2*(2^d)≤B)
    (hSeparate : source+2*(2^d)≤output ∨ output+2*(2^d)≤source)
    (f : Polynomial ℂ) (hf : f.degree<((2^d:ℕ):WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=address k 11) (hM : s.indices 0=2^d)
    (hN : s.indices 1=2^d) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hB : s.indices 17=B) (hWords : ∀ i<2^d, readComplex s.memory source i=f.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 12 ∧
      ticks≤NLAPolynomialLogExecution.logClock k (2^d) (2^d)+1 ∧
      (∀ i<2^d, readComplex final.memory output i=
        (PowerSeries.trunc (2^d) (PowerSeries.logOf (f : PowerSeries ℂ))).coeff i) ∧
      (∀ z, (z<output ∨ output+2*(2^d)≤z) →
        (z<B ∨ NLAPolynomialLogLayout.workspaceEnd k (2^d) B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hOut,hCapacity,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩ :=
    NLAPolynomialLogExecution.rootProgram_correct k (2^d) (2^d) source output B hk (pow_pos (by decide) _)
      hSourceBefore hOutputBefore hSeparate f hf hf0 {s with pc := 0} rfl hM hN hSource hOutput hB hWords
  rw [NLAPolynomialExpLayout.power_capacity] at hm
  exact ⟨ticks+1,callResult k 11 12 result,
    execute_call k 11 12 (NLAPolynomialLogProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hw,hm,hi,hr⟩

theorem subtract_execution (k P source output : ℕ) (L g : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address k 14) (hCount : s.indices 0=P)
    (hSource : s.indices 16=source) (hOutput : s.indices 17=output)
    (hScalar : NLAToomWeightedAccumulate.inputValue s=(-1 : ℂ))
    (hSeparate : output+2*P≤source ∨ source+2*P≤output)
    (hL : ∀ i<P, readComplex s.memory output i=L.coeff i)
    (hg : ∀ i<P, readComplex s.memory source i=g.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 15 ∧
      ticks≤22*P+6 ∧ (∀ i<P, readComplex final.memory output i=(L-g).coeff i) ∧
      (∀ z, z<output ∨ output+2*P≤z → final.memory z=s.memory z) ∧
      (∀ r, 6≤r → final.indices r=s.indices r) ∧ (∀ r, 7≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,hw,hm,hP,hi,hr,ht⟩ :=
    NLAToomWeightedAccumulate.accumulateProgram_correct P source output (-1) {s with pc := 0}
      rfl hCount hSource hOutput hScalar hSeparate
  refine ⟨ticks+1,callResult k 14 15 result,
    execute_call k 14 15 NLAToomWeightedAccumulate.accumulateProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,?_,hm,hi,hr⟩
  intro i hi'
  have h : readComplex result.memory output i=readComplex s.memory output i+(-1)*readComplex s.memory source i := hw i hi'
  rw [hL i hi',hg i hi'] at h
  have hNorm : readComplex result.memory output i=(L-g).coeff i := by
    rw [coeff_sub,h]
    ring
  simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hNorm

theorem product_execution (k P a b output : ℕ) (hk : 2≤k) (hPositive : 0<P)
    (p q : Polynomial ℂ) (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hBeforeA : a+2*P≤output) (hBeforeB : b+2*P≤output)
    (s : MachineState) (hpc : s.pc=address k 20) (hP : s.indices 0=P)
    (hA : s.indices 15=a) (hB : s.indices 16=b) (hOutput : s.indices 17=output)
    (hScratch : s.indices 18=output+4*P)
    (hWordsA : ∀ i<P, readComplex s.memory a i=p.coeff i)
    (hWordsB : ∀ i<P, readComplex s.memory b i=q.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 21 ∧
      ticks≤NLAToomRootExecution.rootClock k P+1 ∧
      (∀ i<2*P-1, readComplex final.memory output i=(p*q).coeff i) ∧
      (∀ z, z<output ∨ output+4*P+NLAToomRootExecution.scratchWords k P≤z → final.memory z=s.memory z) ∧
      (∀ r, 1024≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hpResult,hw,hm,hi,hr,ht⟩ :=
    NLAToomRootExecution.root_execution k P a b output hk hPositive p q hp hq
      (Or.inl hBeforeA) (Or.inl hBeforeB) {s with pc := 0} rfl hP hA hB hOutput hScratch hWordsA hWordsB
  refine ⟨ticks+1,callResult k 20 21 result,
    execute_call k 20 21 (NLAToomRootProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,?_,?_,?_,?_⟩
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hw
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hm
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hi
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hr

end NLAPolynomialExpNonlinearCalls

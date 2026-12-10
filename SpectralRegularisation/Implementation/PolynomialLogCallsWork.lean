module

/- Concrete callee executions at every fixed logarithm callsite, including
   each charged copy-self return. No trace or reciprocal table is an input. -/
public import SpectralRegularisation.Implementation.PolynomialLogSetupWork
public import SpectralRegularisation.Implementation.PolynomialLogLayoutWork
public import SpectralRegularisation.Implementation.PolynomialLogPrefixWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialLogProgram NLANewtonReciprocal NLAPolynomialPrefixIntegral

theorem reciprocal_execution (k M N source B : ℕ) (hk : 2≤k)
    (hBefore : source+2*M≤B) (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0≠0)
    (s : MachineState) (hpc : s.pc=address k 1) (hM : s.indices 1041=M) (hN : s.indices 1042=N)
    (hSource : s.indices 1040=source) (hB : s.indices 1026=B)
    (hWords : ∀ i<M, readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    let K := Nat.clog 2 (max M N)
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 2 ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+38*P+3*K+126 ∧
      final.indices 1036=K ∧ final.indices 1024=P ∧ final.indices 1026=B ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<P, readComplex final.memory B i=f.coeff i) ∧
      (∀ i<P, readComplex final.memory (B+2*P) i=(inverseApprox f K).coeff i) ∧
      (∀ z, z<B ∨ B+10*P+NLAToomRootExecution.scratchWords k P≤z → final.memory z=s.memory z) ∧
      (∀ r, 1037≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,hK,hP,hP2,hBase,hMP,hNP,hPositive,hUpper,hF,hInverse,hCanonical,hm,hi,hr,ht⟩ :=
    NLATruncatedReciprocalMachine.reciprocalProgram_correct (NLAToomRootProgram.rootProgram k)
      (NLAToomRootExecution.scratchWords k) (NLAToomRootExecution.rootClock k)
      (NLAToomProductBackend.productBackend k hk) M N source B (Or.inl hBefore) f hf hf0
      {s with pc := 0} rfl hM hN hSource hB hWords
  exact ⟨ticks+1,callResult k 1 2 result,
    execute_call k 1 2 (NLATruncatedReciprocalMachine.reciprocalProgram (NLAToomRootProgram.rootProgram k))
      (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hK,hP,hBase,hMP,hNP,hPositive,hUpper,hF,hInverse,hm,hi,hr⟩

theorem derivative_execution (k P source output : ℕ) (f : Polynomial ℂ)
    (hf : f.degree<(P:WithBot ℕ)) (hSeparate : source+2*P≤output)
    (s : MachineState) (hpc : s.pc=address k 3) (hP : s.indices 0=P)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<P, readComplex s.memory source i=f.coeff i) :
    f.derivative.degree<((P-1:ℕ):WithBot ℕ) ∧
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 4 ∧
      ticks ≤ 13*(P-1)+9 ∧ final.indices 0=P-1 ∧
      (∀ i<P-1, readComplex final.memory output i=f.derivative.coeff i) ∧
      (∀ z, z<output ∨ output+2*(P-1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  obtain ⟨hDegree,ticks,result,he,hh,hp,ht,hCount,hw,hm,hi,hr⟩ :=
    NLAPolynomialDerivativeProgram.derivativeProgram_polynomial_correct P source output f hf (Or.inl hSeparate)
      {s with pc := 0} rfl hP hSource hOutput hWords
  exact ⟨hDegree,ticks+1,callResult k 3 4 result,
    execute_call k 3 4 NLAPolynomialDerivativeMachine.derivativeProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hCount,hw,hm,hi,hr⟩

theorem pad_execution (k P m source output : ℕ) (p : Polynomial ℂ)
    (hp : p.degree<(m:WithBot ℕ)) (hmP : m≤P) (hSeparate : source+2*m≤output)
    (s : MachineState) (hpc : s.pc=address k 5) (hP : s.indices 0=P) (hM : s.indices 1=m)
    (hSource : s.indices 16=source) (hOutput : s.indices 17=output)
    (hWords : ∀ i<m, readComplex s.memory source i=p.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 6 ∧
      ticks ≤ 19*P+28 ∧ final.indices 0=P ∧
      (∀ i<P, readComplex final.memory output i=p.coeff i) ∧
      (∀ z, z<output ∨ output+2*P≤z → final.memory z=s.memory z) ∧
      (∀ r, 34≤r → final.indices r=s.indices r) ∧ (∀ r, 1≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hpResult,hOut,ht⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct P m source output p hmP (Or.inr (Or.inr hSeparate))
      {s with pc := 0} rfl hP hM hSource hOutput hWords
  refine ⟨ticks+1,callResult k 5 6 result,
    execute_call k 5 6 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hOut.count,?_,hOut.memory,hOut.indices,hOut.registers⟩
  intro i hi
  change readComplex result.memory output i=p.coeff i
  simpa only [truncate_eq_self m p hp] using hOut.coefficients i hi

theorem product_execution (k P a b output : ℕ) (hk : 2≤k) (hPositive : 0<P)
    (p q : Polynomial ℂ) (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hBeforeA : a+2*P≤output) (hBeforeB : b+2*P≤output)
    (s : MachineState) (hpc : s.pc=address k 7) (hP : s.indices 0=P)
    (hA : s.indices 15=a) (hB : s.indices 16=b) (hOutput : s.indices 17=output)
    (hScratch : s.indices 18=output+4*P)
    (hWordsA : ∀ i<P, readComplex s.memory a i=p.coeff i)
    (hWordsB : ∀ i<P, readComplex s.memory b i=q.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 8 ∧
      ticks ≤ NLAToomRootExecution.rootClock k P+1 ∧
      (∀ i<2*P-1, readComplex final.memory output i=(p*q).coeff i) ∧
      (∀ z, z<output ∨ output+4*P+NLAToomRootExecution.scratchWords k P≤z → final.memory z=s.memory z) ∧
      (∀ r, 1024≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hpResult,hw,hm,hi,hr,ht⟩ :=
    NLAToomRootExecution.root_execution k P a b output hk hPositive p q hp hq
      (Or.inl hBeforeA) (Or.inl hBeforeB) {s with pc := 0} rfl hP hA hB hOutput hScratch hWordsA hWordsB
  exact ⟨ticks+1,callResult k 7 8 result,
    execute_call k 7 8 (NLAToomRootProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hw,hm,hi,hr⟩

theorem integration_execution (k N source output : ℕ) (p : Polynomial ℂ) (hN : 0<N)
    (hSeparate : output+2*N≤source) (s : MachineState) (hpc : s.pc=address k 9)
    (hCount : s.indices 0=N-1) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N-1, readComplex s.memory source i=p.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 10 ∧
      ticks ≤ 14*(N-1)+14 ∧ final.indices 0=N ∧
      (∀ i<N, readComplex final.memory output i=(integratePrefix (N-1) p).coeff i) ∧
      (∀ z, z<output ∨ output+2*N≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  have hCountN : N-1+1=N := Nat.sub_add_cancel hN
  obtain ⟨hDegree,ticks,result,he,hh,hp,ht,hCountResult,hw,hm,hi,hr⟩ :=
    NLAPolynomialIntegrationProgram.integrationProgram_polynomial_correct (N-1) source output p
      (Or.inr (by simpa only [hCountN] using hSeparate)) {s with pc := 0} rfl hCount hSource hOutput hWords
  refine ⟨ticks+1,callResult k 9 10 result,
    execute_call k 9 10 NLAPolynomialIntegrationMachine.integrationProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,?_,?_,?_,hi,hr⟩
  · change result.indices 0=N
    simpa only [hCountN] using hCountResult
  · change ∀ i<N, readComplex result.memory output i=(integratePrefix (N-1) p).coeff i
    simpa only [hCountN] using hw
  · change ∀ z, z<output ∨ output+2*N≤z → result.memory z=s.memory z
    simpa only [hCountN] using hm

end NLAPolynomialLogCalls

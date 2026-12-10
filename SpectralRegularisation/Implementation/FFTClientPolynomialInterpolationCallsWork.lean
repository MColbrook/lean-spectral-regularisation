module

/- Attributed source port of PolynomialInterpolationCallsWork; original pinned source SHA256 dfe07a6953b07be40fb96ec75b27faa902f5dc9373980e9678264c9fff0278ba. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialInterpolationProgram
open NLAPolynomialProductTreeLayout NLAFFTClientPolynomialMultipointLayout
open NLAPolynomialInterpolationAlgebra

theorem pointProduct_eq_actual (m : ℕ) (points : ℕ→ℂ) :
    pointProduct m points=NLAPolynomialProductTreeProduct.pointProduct m points := rfl

theorem product_execution (k m source valuesSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=address k 1) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hB : s.indices 17=B)
    (hWords : ∀ i<m, readComplex s.memory source i=points i)
    (hValues : ∀ i<m, readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 2 ∧
      ticks≤NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+1 ∧ m≤2^Nat.clog 2 m ∧
      final.indices 2201=2^Nat.clog 2 m ∧ final.indices 2202=Nat.clog 2 m ∧
      final.indices 2205=2^Nat.clog 2 m+1 ∧
      final.indices 2206=levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (pointProduct m points).degree<((2^Nat.clog 2 m+1:ℕ):WithBot ℕ) ∧
      (∀ c<2^Nat.clog 2 m+1, readComplex final.memory (final.indices 2206) c=(pointProduct m points).coeff c) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ i<m, readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<B ∨ treeEnd B (67*k+4) (Nat.clog 2 m)≤z → final.memory z=s.memory z) ∧
      (∀ r, 2230≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,ht,hSize,hUpper,hL,hK,hNodes,hCapacity,hRoot,hMonic,hDegree,hCoeffs,hRows,hPoints,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialProductTree.treeProgram_correct k m source B hk points hPointBefore {s with pc := 0} rfl hM hSource hB hWords
  have hDegreeBound : (pointProduct m points).degree<((2^Nat.clog 2 m+1:ℕ):WithBot ℕ) := by
    rw [pointProduct_eq_actual,Polynomial.degree_eq_natDegree hMonic.ne_zero,hDegree]
    exact_mod_cast (by omega : m<2^Nat.clog 2 m+1)
  refine ⟨ticks+1,callResult k 1 2 result,
    execute_call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,by simpa only [hL] using hSize,hL,hK,hCapacity,hRoot,hDegreeBound,?_,hPoints,?_,hm,hi,hr⟩
  · intro c hc
    change readComplex result.memory (result.indices 2206) c=_
    simpa only [pointProduct_eq_actual] using hCoeffs c (by rw [hCapacity];exact hc)
  · intro i hi'
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory result.memory valuesSource m B
      (by intro z hz;exact hm z (Or.inl hz)) hValuesBefore i hi').trans (hValues i hi')

theorem derivative_execution (k N input output : ℕ) (p : Polynomial ℂ)
    (hp : p.degree<(N:WithBot ℕ)) (hSeparate : input+2*N≤output)
    (s : MachineState) (hpc : s.pc=address k 3) (hN : s.indices 0=N)
    (hInput : s.indices 15=input) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N, readComplex s.memory input i=p.coeff i) :
    p.derivative.degree<((N-1:ℕ):WithBot ℕ) ∧
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 4 ∧
      ticks≤13*(N-1)+9 ∧ final.indices 0=N-1 ∧
      (∀ i<N-1, readComplex final.memory output i=p.derivative.coeff i) ∧
      (∀ z, z<output ∨ output+2*(N-1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  obtain ⟨hDegree,ticks,result,he,hh,hpResult,ht,hCount,hw,hm,hi,hr⟩ :=
    NLAPolynomialDerivativeProgram.derivativeProgram_polynomial_correct N input output p hp (Or.inl hSeparate)
      {s with pc := 0} rfl hN hInput hOutput hWords
  exact ⟨hDegree,ticks+1,callResult k 3 4 result,
    execute_call k 3 4 NLAPolynomialDerivativeMachine.derivativeProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hCount,hw,hm,hi,hr⟩

theorem multipoint_execution (k N m psrc source B : ℕ) (hk : 32≤k) (p : Polynomial ℂ) (points : ℕ→ℂ)
    (hp : p.degree<(N:WithBot ℕ)) (hPBefore : psrc+2*N≤B) (hBefore : source+2*m≤B)
    (s : MachineState) (hpc : s.pc=address k 5) (hN : s.indices 0=N) (hM : s.indices 1=m)
    (hP : s.indices 15=psrc) (hSource : s.indices 16=source) (hB : s.indices 17=B)
    (hPWords : ∀ i<N, readComplex s.memory psrc i=p.coeff i)
    (hWords : ∀ i<m, readComplex s.memory source i=points i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 6 ∧
      ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+1 ∧
      final.indices 2636=remainderBase (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ i<m, readComplex final.memory (final.indices 2636) i=p.eval (points i)) ∧
      (∀ i<m, readComplex final.memory source i=points i) ∧
      (∀ z, z<B ∨ workspaceEnd k (workspace (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m))
        N (2^Nat.clog 2 m)≤z → final.memory z=s.memory z) ∧
      (∀ r, 2700≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hpResult,ht,hSize,hL,hK,hCount,hWidth,hOutput,hValues,hCoeffs,hPoints,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialMultipointExecution.multipointProgram_correct k N m psrc source B hk p points hp hPBefore hBefore
      {s with pc := 0} rfl hN hM hP hSource hB hPWords hWords
  exact ⟨ticks+1,callResult k 5 6 result,
    execute_call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hOutput,hValues,hPoints,hm,hi,hr⟩

theorem weights_execution (k m source denominators output : ℕ) (points values : ℕ→ℂ)
    (hDistinct : Set.InjOn points (Finset.range m)) (hValuesBefore : source+2*m≤output)
    (hDenBefore : denominators+2*m≤output) (s : MachineState) (hpc : s.pc=address k 7)
    (hM : s.indices 0=m) (hSource : s.indices 15=source) (hDen : s.indices 16=denominators) (hOutput : s.indices 17=output)
    (hValues : ∀ i<m, readComplex s.memory source i=values i)
    (hDerivatives : ∀ i<m, readComplex s.memory denominators i=(pointProduct m points).derivative.eval (points i)) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 8 ∧ ticks≤31*m+10 ∧
      (∀ i<m, readComplex final.memory output i=nodeWeight m points values i) ∧
      (∀ z, z<output ∨ output+2*m≤z → final.memory z=s.memory z) ∧
      (∀ r, 2750≤r → final.indices r=s.indices r) ∧ (∀ r, 8≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,ht,hpResult,hw,hm,hi,hr⟩ :=
    NLAPolynomialInterpolationWeights.weightsProgram_correct m source denominators output points values hDistinct
      (Or.inl hValuesBefore) (Or.inl hDenBefore) {s with pc := 0} rfl hM hSource hDen hOutput hValues hDerivatives
  exact ⟨ticks+1,callResult k 7 8 result,
    execute_call k 7 8 NLAComplexQuotientArrayProgram.arrayProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hw,hm,hi,hr⟩

theorem weighted_execution (k m source weightsSource B : ℕ) (hk : 32≤k) (points values : ℕ→ℂ)
    (hPointBefore : source+2*m≤B) (hWeightBefore : weightsSource+2*m≤B)
    (s : MachineState) (hpc : s.pc=address k 9) (hM : s.indices 0=m)
    (hSource : s.indices 15=source) (hWeights : s.indices 16=weightsSource) (hB : s.indices 17=B)
    (hPoints : ∀ i<m, readComplex s.memory source i=points i)
    (hWords : ∀ i<m, readComplex s.memory weightsSource i=nodeWeight m points values i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 10 ∧
      ticks≤NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+1 ∧
      final.indices 3114=2^Nat.clog 2 m+1 ∧
      final.indices 3116=levelBase (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k B (Nat.clog 2 m))
        (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ c<final.indices 3114, readComplex final.memory (final.indices 3116) c=(interpolant m points values).coeff c) ∧
      (∀ z, z<B ∨ levelBase (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k B (Nat.clog 2 m))
        (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 3140≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hpResult,ht,hSize,hL,hK,hNodes,hCapacity,hRoot,hCoeffs,hProducts,hWeighted,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialWeightedTreeExecution.rootProgram_correct k m source weightsSource B hk points (nodeWeight m points values)
      hPointBefore hWeightBefore {s with pc := 0} rfl hM hSource hWeights hB hPoints hWords
  refine ⟨ticks+1,callResult k 9 10 result,
    execute_call k 9 10 (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k) (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,hCapacity,hRoot,?_,hm,hi,hr⟩
  intro c hc
  change readComplex result.memory (result.indices 3116) c=_
  simpa only [←interpolant_eq_weightedProduct] using hCoeffs c hc

end NLAFFTClientPolynomialInterpolationCalls

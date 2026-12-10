module

/- Attributed source port of BatchedNodeWeightedExecutionWork; original pinned source SHA256 a38fe69f00d90a8942687c731e92f30973855f97f771a06f96815edf240709f3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationDataWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSourceWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeWeightedExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedNodeInterpolationData NLAFFTClientPolynomialCoefficientArrayView

def rowProgram (K : ℕ) : Program := sequenceProgram (program setupAssignments)
  (sequenceProgram (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))))

def rowClock (K n : ℕ) : ℕ:=NLAFFTClientPolynomialWeightedTreeExecution.treeClock K n+12*n+25

def scratchEnd (K n arena : ℕ) : ℕ:=NLAPolynomialProductTreeLayout.levelBase
  (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase K arena (Nat.clog 2 n))
    (2*(67*K+4)) (Nat.clog 2 n) (Nat.clog 2 n+1)

theorem relocate_memory (offset : ℕ) (s : MachineState) : (relocateState offset s).memory=s.memory:=by rfl
theorem relocate_indices (offset : ℕ) (s : MachineState) : (relocateState offset s).indices=s.indices:=by rfl
theorem relocate_registers (offset : ℕ) (s : MachineState) : (relocateState offset s).registers=s.registers:=by rfl

theorem rowProgram_correct (K n nodes valuesSource output arena : ℕ) (hK : 32 ≤ K)
    (points values : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=0)
    (h0 : s.indices 0=n) (h15 : s.indices 15=nodes) (h16 : s.indices 16=valuesSource)
    (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : valuesSource+2*n ≤ output)
    (hOutputBefore : output+2*n ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i)
    (hValues : ∀ i<n,NLAPolynomialDegree.readComplex s.memory valuesSource i=values i) :
    ∃ ticks t,execute (rowProgram K) ticks s=some t ∧ Halted (rowProgram K) t ∧
      ticks ≤ rowClock K n ∧ t.indices 0=n ∧ t.indices 15=output ∧ t.indices 16=output+2*n ∧
      rowPolynomial t.memory output n 0=NLAPolynomialInterpolationAlgebra.weightedProduct (Finset.range n) points values ∧
      (∀ z,(z<output ∨ output+2*n ≤ z) →
        (z<arena ∨ scratchEnd K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,34200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run setupAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct setupAssignments s hp
  obtain ⟨cacheA,a0,a15,a16,a17⟩:=setup_values n nodes valuesSource output arena s h0 h15 h16 h17 h18
  obtain ⟨tb,b,eb,hb,_bpc,cb,_bCount,_bPower,_bDepth,_bLeaves,bCapacity,bPointer,bCoeffs,_bTree,_bWeighted,mb,ib,rb⟩:=
    NLAFFTClientPolynomialWeightedTreeExecution.rootProgram_correct K n nodes valuesSource arena hK points values
      (by omega) (by omega) {a with pc:=0} rfl a0 a15 a16 a17
        (by simpa only [a,run_memory] using hPoints) (by simpa only [a,run_memory] using hValues)
  have bDegree : (NLAPolynomialInterpolationAlgebra.weightedProduct (Finset.range n) points values).degree < (n : WithBot ℕ) := by
    simpa only [Finset.card_range] using NLAPolynomialInterpolationTreeAlgebra.weightedProduct_degree (Finset.range n) points values
  have bLower : arena ≤ b.indices 3116 := by
    rw [bPointer]
    dsimp only [NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase,NLAPolynomialProductTreeLayout.levelBase]
    omega
  have cacheB : Cached n nodes valuesSource output arena b:=cached_transfer n nodes valuesSource output arena a b
    cacheA (fun i hi=>ib i (by omega))
  have cacheB0 : Cached n nodes valuesSource output arena {b with pc:=0}:=
    cached_transfer n nodes valuesSource output arena b _ cacheB (fun _ _=>rfl)
  let c:=run copyAssignments {b with pc:=0}
  obtain ⟨ec,hc,_⟩:=program_correct copyAssignments {b with pc:=0} rfl
  obtain ⟨c0,c15,c16⟩:=copy_values n nodes valuesSource output arena {b with pc:=0} cacheB0
  have cacheC : Cached n nodes valuesSource output arena c:=copy_cached n nodes valuesSource output arena _ cacheB0
  obtain ⟨td,d,ed,hd,wordsD,md,_d0,id,cd⟩:=copyWordsProgram_correct (2*n) (b.indices 3116) output
    {c with pc:=0} rfl c0 c15 c16 (Or.inl (hOutputBefore.trans bLower))
  have rd:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 td {c with pc:=0} d
    NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes ed
  have cacheD : Cached n nodes valuesSource output arena d:=cached_transfer n nodes valuesSource output arena c d
    cacheC (fun i hi=>id i (by omega))
  have cacheD0 : Cached n nodes valuesSource output arena {d with pc:=0}:=
    cached_transfer n nodes valuesSource output arena d _ cacheD (fun _ _=>rfl)
  let e:=run returnAssignments {d with pc:=0}
  obtain ⟨ee,he,_⟩:=program_correct returnAssignments {d with pc:=0} rfl
  obtain ⟨e0,e15,e16⟩:=return_values n nodes valuesSource output arena {d with pc:=0} cacheD0
  have copied : ∀ i<n,NLAPolynomialDegree.readComplex d.memory output i=
      (NLAPolynomialInterpolationAlgebra.weightedProduct (Finset.range n) points values).coeff i := by
    have hh:=NLAFFTClientPolynomialArrayInterpolationCopy.copied_coefficients b.memory d.memory (b.indices 3116)
      output 0 n (NLAPolynomialInterpolationAlgebra.weightedProduct (Finset.range n) points values)
      (by simpa only [c,run_memory,Nat.mul_zero,Nat.add_zero] using wordsD)
      (fun i hi=>bCoeffs i (by rw [bCapacity];have h:=Nat.le_pow_clog (by decide : 1<2) n;omega))
    simpa only [Nat.zero_mul,Nat.zero_add] using hh
  let copyTail:=relocateState copyWordsProgram.length e
  have eCopyTail:=execute_sequence copyWordsProgram (program returnAssignments) {c with pc:=0} d e td 4 ed hd
    (by simpa only [return_length] using ee)
  have hCopyTail : Halted (sequenceProgram copyWordsProgram (program returnAssignments)) copyTail:=halted_sequence _ _ e he
  let setupTail:=relocateState (program copyAssignments).length copyTail
  have eSetupTail:=execute_sequence (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))
    {b with pc:=0} c copyTail 3 (td+1+4) (by simpa only [copy_length] using ec) hc eCopyTail
  have hSetupTail : Halted (sequenceProgram (program copyAssignments)
      (sequenceProgram copyWordsProgram (program returnAssignments))) setupTail:=halted_sequence _ _ copyTail hCopyTail
  let interpolationTail:=relocateState (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram K).length setupTail
  have eInterpolationTail:=execute_sequence (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments)))
      {a with pc:=0} b setupTail tb (3+1+(td+1+4)) eb hb eSetupTail
  have hInterpolationTail : Halted (sequenceProgram (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram K)
      (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))))
        interpolationTail:=halted_sequence _ _ setupTail hSetupTail
  let t:=relocateState (program setupAssignments).length interpolationTail
  have eAll:=execute_sequence (program setupAssignments)
    (sequenceProgram (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram K) (sequenceProgram (program copyAssignments)
      (sequenceProgram copyWordsProgram (program returnAssignments)))) s a interpolationTail 8 (tb+1+(3+1+(td+1+4)))
        (by simpa only [setup_length] using ea) ha eInterpolationTail
  have hAll : Halted (rowProgram K) t:=halted_sequence _ _ interpolationTail hInterpolationTail
  have hMem : t.memory=d.memory:=by simp only [t,interpolationTail,setupTail,copyTail,relocate_memory,e,run_memory]
  have hIdx : t.indices=e.indices:=by simp only [t,interpolationTail,setupTail,copyTail,relocate_indices]
  have hRegs : t.registers=e.registers:=by simp only [t,interpolationTail,setupTail,copyTail,relocate_registers]
  refine ⟨8+1+(tb+1+(3+1+(td+1+4))),t,eAll,hAll,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [rowClock]
    omega
  · rw [hIdx]
    exact e0
  · rw [hIdx]
    exact e15
  · rw [hIdx]
    exact e16
  · apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words _ output n 0 _ bDegree
    intro i hi
    rw [hMem]
    simpa only [Nat.zero_mul,Nat.zero_add] using copied i hi
  · intro z hz hs
    rw [hMem]
    exact (md z hz).trans ((congrFun (run_memory copyAssignments {b with pc:=0}) z).trans
      ((mb z hs).trans (congrFun (run_memory setupAssignments s) z)))
  · intro i hi
    rw [hIdx]
    exact (assignments_high returnAssignments (Or.inr (Or.inr rfl)) {d with pc:=0} i hi).trans
      ((id i (by omega)).trans ((assignments_high copyAssignments (Or.inr (Or.inl rfl)) {b with pc:=0} i hi).trans
        ((ib i (by omega)).trans (assignments_high setupAssignments (Or.inl rfl) s i hi))))
  · intro i hi
    rw [hRegs]
    exact (congrFun (run_reals returnAssignments {d with pc:=0}) i).trans
      ((rd i hi).trans ((congrFun (run_reals copyAssignments {b with pc:=0}) i).trans
        ((rb i hi).trans (congrFun (run_reals setupAssignments s) i))))

end NLAFFTClientBatchedNodeWeightedExecution

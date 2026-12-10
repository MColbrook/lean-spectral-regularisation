module

/- Attributed source port of CauchyNodeProductExecutionWork; original pinned source SHA256 f6ca7530c22a0e1d224e7a1e594b08ec5d30c13eaf934627ee62e4bba6d00509. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyNodeProductDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyNodeProductExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientCauchyNodeProductData NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedNodeInterpolationExecution

def nodeProgram (K : ℕ) : Program:=sequenceProgram (program setupAssignments)
  (sequenceProgram (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))))

def nodeClock (K n : ℕ) : ℕ:=NLAFFTClientPolynomialProductTreeRootExecution.treeClock K n+12*(n+1)+25
def scratchEnd (K n arena : ℕ) : ℕ:=NLAPolynomialProductTreeLayout.levelBase arena (67*K+4)
  (Nat.clog 2 n) (Nat.clog 2 n+1)

theorem nodeProgram_correct (K n nodes output arena : ℕ) (hK : 32 ≤ K) (points : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=0) (h0 : s.indices 0=n) (h15 : s.indices 15=nodes)
    (h16 : s.indices 16=output) (h17 : s.indices 17=arena)
    (hSourceBefore : nodes+2*n ≤ output) (hOutputBefore : output+2*(n+1) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks t,execute (nodeProgram K) ticks s=some t ∧ Halted (nodeProgram K) t ∧
      ticks ≤ nodeClock K n ∧ t.indices 0=n+1 ∧ t.indices 15=output ∧ t.indices 16=output+2*(n+1) ∧
      rowPolynomial t.memory output (n+1) 0=NLAPolynomialProductTreeProduct.pointProduct n points ∧
      (NLAPolynomialProductTreeProduct.pointProduct n points).Monic ∧
      (NLAPolynomialProductTreeProduct.pointProduct n points).natDegree=n ∧
      (∀ z,(z<output ∨ output+2*(n+1) ≤ z) → (z<arena ∨ scratchEnd K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run setupAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct setupAssignments s hp
  have cacheA:=setup_values n nodes output arena s h0 h15 h16 h17
  have a0 : a.indices 0=n:=by simpa [a,setupAssignments,run,applyAssignment,destination,value] using h0
  have a15 : a.indices 15=nodes:=by simpa [a,setupAssignments,run,applyAssignment,destination,value] using h15
  have a17 : a.indices 17=arena:=by simpa [a,setupAssignments,run,applyAssignment,destination,value] using h17
  obtain ⟨tb,b,eb,hb,_bpc,cb,bSize,_bUpper,bPower,_bDepth,_bNode,bCapacity,bPointer,monic,degree,coeff,_levels,_nodeWords,mb,ib,rb⟩:=
    NLAFFTClientPolynomialProductTree.treeProgram_correct K n nodes arena hK points (by omega) {a with pc:=0}
      rfl a0 a15 a17 (by simpa only [a,run_memory] using hPoints)
  have bLower : arena ≤ b.indices 2206 := by
    rw [bPointer]
    dsimp only [NLAPolynomialProductTreeLayout.levelBase]
    omega
  have cacheB : Cached n nodes output arena b:=cached_transfer n nodes output arena a b cacheA (fun i hi=>ib i (by omega))
  have cacheB0 : Cached n nodes output arena {b with pc:=0}:=cached_transfer n nodes output arena b _ cacheB (fun _ _=>rfl)
  let c:=run copyAssignments {b with pc:=0}
  obtain ⟨ec,hc,_⟩:=program_correct copyAssignments {b with pc:=0} rfl
  obtain ⟨c0,c15,c16⟩:=copy_values n nodes output arena {b with pc:=0} cacheB0
  have cacheC:=copy_cached n nodes output arena {b with pc:=0} cacheB0
  obtain ⟨td,d,ed,hd,wordsD,md,_d0,id,cd⟩:=copyWordsProgram_correct (2*(n+1)) (b.indices 2206) output
    {c with pc:=0} rfl c0 c15 c16 (Or.inl (hOutputBefore.trans bLower))
  have rd:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 td {c with pc:=0} d
    NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes ed
  have cacheD : Cached n nodes output arena d:=cached_transfer n nodes output arena c d cacheC (fun i hi=>id i (by omega))
  have cacheD0 : Cached n nodes output arena {d with pc:=0}:=cached_transfer n nodes output arena d _ cacheD (fun _ _=>rfl)
  let e:=run returnAssignments {d with pc:=0}
  obtain ⟨ee,he,_⟩:=program_correct returnAssignments {d with pc:=0} rfl
  obtain ⟨e0,e15,e16⟩:=return_values n nodes output arena {d with pc:=0} cacheD0
  have copied : ∀ i<n+1,NLAPolynomialDegree.readComplex d.memory output i=
      (NLAPolynomialProductTreeProduct.pointProduct n points).coeff i := by
    have hh:=NLAFFTClientPolynomialArrayInterpolationCopy.copied_coefficients b.memory d.memory (b.indices 2206) output 0 (n+1)
      (NLAPolynomialProductTreeProduct.pointProduct n points)
      (by simpa only [c,run_memory,Nat.mul_zero,Nat.add_zero] using wordsD)
      (fun i hi=>coeff i (by omega))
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
  let treeTail:=relocateState (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram K).length setupTail
  have eTreeTail:=execute_sequence (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments)))
      {a with pc:=0} b setupTail tb (3+1+(td+1+4)) eb hb eSetupTail
  have hTreeTail : Halted (sequenceProgram (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram K)
      (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments)))) treeTail:=
    halted_sequence _ _ setupTail hSetupTail
  let t:=relocateState (program setupAssignments).length treeTail
  have eAll:=execute_sequence (program setupAssignments)
    (sequenceProgram (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram K) (sequenceProgram (program copyAssignments)
      (sequenceProgram copyWordsProgram (program returnAssignments)))) s a treeTail 8 (tb+1+(3+1+(td+1+4)))
        (by simpa only [setup_length] using ea) ha eTreeTail
  have hAll : Halted (nodeProgram K) t:=halted_sequence _ _ treeTail hTreeTail
  have hMem : t.memory=d.memory:=by simp only [t,treeTail,setupTail,copyTail,relocate_memory,e,run_memory]
  have hIdx : t.indices=e.indices:=by simp only [t,treeTail,setupTail,copyTail,relocate_indices]
  have hRegs : t.registers=e.registers:=by simp only [t,treeTail,setupTail,copyTail,relocate_registers]
  refine ⟨8+1+(tb+1+(3+1+(td+1+4))),t,eAll,hAll,?_,?_,?_,?_,?_,monic,degree,?_,?_,?_⟩
  · dsimp only [nodeClock]
    omega
  · rw [hIdx]
    exact e0
  · rw [hIdx]
    exact e15
  · rw [hIdx]
    exact e16
  · have hDegree : (NLAPolynomialProductTreeProduct.pointProduct n points).degree<((n+1:ℕ):WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree monic.ne_zero,degree]
      exact_mod_cast Nat.lt_succ_self n
    apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words _ output (n+1) 0 _ hDegree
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

end NLAFFTClientCauchyNodeProductExecution

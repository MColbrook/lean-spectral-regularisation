module

/- Attributed source port of BatchedNodeEvaluationExecutionWork; original pinned source SHA256 852f45f9653e9d11b69815b6a3e8dc27bb7a4b2b4502216b8184b41124b96606. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedNodeEvaluationData NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedNodeInterpolationExecution

def rowProgram (K : ℕ) : Program:=sequenceProgram (program setupAssignments)
  (sequenceProgram (NLAFFTClientPolynomialMultipointProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))))
def rowClock (K count points : ℕ) : ℕ:=NLAFFTClientPolynomialMultipointExecution.multipointClock K count points+12*points+26
def scratchEnd (K count points arena : ℕ) : ℕ:=
  NLAFFTClientPolynomialMultipointLayout.workspaceEnd K
    (NLAFFTClientPolynomialMultipointLayout.workspace
      (NLAFFTClientPolynomialMultipointLayout.treeEnd arena (67*K+4) (Nat.clog 2 points))
        (2^Nat.clog 2 points) (Nat.clog 2 points)) count (2^Nat.clog 2 points)

theorem copied_complex (before after : ℕ → ℝ) (source output count : ℕ)
    (hWords : ∀ i<2*count,after (output+i)=before (source+i)) :
    ∀ i<count,NLAPolynomialDegree.readComplex after output i=NLAPolynomialDegree.readComplex before source i := by
  intro i hi
  apply Complex.ext <;> dsimp only [NLAPolynomialDegree.readComplex]
  · exact hWords (2*i) (by omega)
  · simpa only [Nat.add_assoc] using hWords (2*i+1) (by omega)

theorem rowProgram_correct (K count points source nodes output arena : ℕ) (hK : 32 ≤ K)
    (nodeValues : ℕ → ℂ) (s : MachineState) (hp : s.pc=0)
    (h0 : s.indices 0=count) (h1 : s.indices 1=points) (h15 : s.indices 15=source)
    (h16 : s.indices 16=nodes) (h17 : s.indices 17=output) (h18 : s.indices 18=arena)
    (hSourceBefore : source+2*count ≤ output) (hNodeBefore : nodes+2*points ≤ output)
    (hOutputBefore : output+2*points ≤ arena)
    (hNodes : ∀ i<points,NLAPolynomialDegree.readComplex s.memory nodes i=nodeValues i) :
    ∃ ticks t,execute (rowProgram K) ticks s=some t ∧ Halted (rowProgram K) t ∧
      ticks ≤ rowClock K count points ∧ t.indices 0=points ∧ t.indices 15=output ∧ t.indices 16=output+2*points ∧
      (∀ i<points,NLAPolynomialDegree.readComplex t.memory output i=
        (rowPolynomial s.memory source count 0).eval (nodeValues i)) ∧
      (∀ z,(z<output ∨ output+2*points ≤ z) → (z<arena ∨ scratchEnd K count points arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,35500 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run setupAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct setupAssignments s hp
  obtain ⟨cacheA,a0,a1,a15,a16,a17⟩:=setup_values count points source nodes output arena s h0 h1 h15 h16 h17 h18
  obtain ⟨tb,b,eb,hb,_bpc,cb,_bsize,_bpower,_bdepth,_bleaves,_bwidth,bPointer,bValues,_bP,_bN,mb,ib,rb⟩:=
    NLAFFTClientPolynomialMultipointExecution.multipointProgram_correct K count points source nodes arena hK
      (rowPolynomial s.memory source count 0) nodeValues (row_degree _ _ _ _) (by omega) (by omega)
        {a with pc:=0} rfl a0 a1 a15 a16 a17 (by
          intro i hi
          rw [row_coefficient s.memory source count 0 i hi]
          simp only [Nat.zero_mul,Nat.zero_add,a,run_memory])
            (by simpa only [a,run_memory] using hNodes)
  have bLower : arena ≤ b.indices 2636 := by
    rw [bPointer]
    dsimp only [NLAFFTClientPolynomialMultipointLayout.remainderBase,NLAFFTClientPolynomialMultipointLayout.treeEnd,
      NLAPolynomialProductTreeLayout.levelBase]
    omega
  have cacheB : Cached count points source nodes output arena b:=
    cached_transfer count points source nodes output arena a b cacheA (fun i hi=>ib i (by omega))
  have cacheB0 : Cached count points source nodes output arena {b with pc:=0}:=
    cached_transfer count points source nodes output arena b _ cacheB (fun _ _=>rfl)
  let c:=run copyAssignments {b with pc:=0}
  obtain ⟨ec,hc,_⟩:=program_correct copyAssignments {b with pc:=0} rfl
  obtain ⟨c0,c15,c16⟩:=copy_values count points source nodes output arena {b with pc:=0} cacheB0
  have cacheC:=copy_cached count points source nodes output arena {b with pc:=0} cacheB0
  obtain ⟨td,d,ed,hd,wordsD,md,_d0,id,cd⟩:=copyWordsProgram_correct (2*points) (b.indices 2636) output
    {c with pc:=0} rfl c0 c15 c16 (Or.inl (hOutputBefore.trans bLower))
  have rd:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 td {c with pc:=0} d
    NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes ed
  have cacheD : Cached count points source nodes output arena d:=
    cached_transfer count points source nodes output arena c d cacheC (fun i hi=>id i (by omega))
  have cacheD0 : Cached count points source nodes output arena {d with pc:=0}:=
    cached_transfer count points source nodes output arena d _ cacheD (fun _ _=>rfl)
  let e:=run returnAssignments {d with pc:=0}
  obtain ⟨ee,he,_⟩:=program_correct returnAssignments {d with pc:=0} rfl
  obtain ⟨e0,e15,e16⟩:=return_values count points source nodes output arena {d with pc:=0} cacheD0
  have copied : ∀ i<points,NLAPolynomialDegree.readComplex d.memory output i=
      (rowPolynomial s.memory source count 0).eval (nodeValues i) := by
    intro i hi
    have h:=copied_complex b.memory d.memory (b.indices 2636) output points
      (by simpa only [c,run_memory] using wordsD) i hi
    exact h.trans (bValues i hi)
  let copyTail:=relocateState copyWordsProgram.length e
  have eCopyTail:=execute_sequence copyWordsProgram (program returnAssignments) {c with pc:=0} d e td 4 ed hd
    (by simpa only [return_length] using ee)
  have hCopyTail : Halted (sequenceProgram copyWordsProgram (program returnAssignments)) copyTail:=halted_sequence _ _ e he
  let setupTail:=relocateState (program copyAssignments).length copyTail
  have eSetupTail:=execute_sequence (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments))
    {b with pc:=0} c copyTail 3 (td+1+4) (by simpa only [copy_length] using ec) hc eCopyTail
  have hSetupTail : Halted (sequenceProgram (program copyAssignments)
      (sequenceProgram copyWordsProgram (program returnAssignments))) setupTail:=halted_sequence _ _ copyTail hCopyTail
  let mpTail:=relocateState (NLAFFTClientPolynomialMultipointProgram.rootProgram K).length setupTail
  have eMPTail:=execute_sequence (NLAFFTClientPolynomialMultipointProgram.rootProgram K)
    (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments)))
      {a with pc:=0} b setupTail tb (3+1+(td+1+4)) eb hb eSetupTail
  have hMPTail : Halted (sequenceProgram (NLAFFTClientPolynomialMultipointProgram.rootProgram K)
      (sequenceProgram (program copyAssignments) (sequenceProgram copyWordsProgram (program returnAssignments)))) mpTail:=
    halted_sequence _ _ setupTail hSetupTail
  let t:=relocateState (program setupAssignments).length mpTail
  have eAll:=execute_sequence (program setupAssignments)
    (sequenceProgram (NLAFFTClientPolynomialMultipointProgram.rootProgram K) (sequenceProgram (program copyAssignments)
      (sequenceProgram copyWordsProgram (program returnAssignments)))) s a mpTail 9 (tb+1+(3+1+(td+1+4)))
        (by simpa only [setup_length] using ea) ha eMPTail
  have hAll : Halted (rowProgram K) t:=halted_sequence _ _ mpTail hMPTail
  have hMem : t.memory=d.memory:=by simp only [t,mpTail,setupTail,copyTail,relocate_memory,e,run_memory]
  have hIdx : t.indices=e.indices:=by simp only [t,mpTail,setupTail,copyTail,relocate_indices]
  have hRegs : t.registers=e.registers:=by simp only [t,mpTail,setupTail,copyTail,relocate_registers]
  refine ⟨9+1+(tb+1+(3+1+(td+1+4))),t,eAll,hAll,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [rowClock]
    omega
  · rw [hIdx]
    exact e0
  · rw [hIdx]
    exact e15
  · rw [hIdx]
    exact e16
  · rw [hMem]
    exact copied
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

end NLAFFTClientBatchedNodeEvaluationExecution

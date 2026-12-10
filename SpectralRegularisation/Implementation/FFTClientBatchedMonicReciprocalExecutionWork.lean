module

/- Attributed source port of BatchedMonicReciprocalExecutionWork; original pinned source SHA256 1581f54ef304b91a17e2d248244a24eaa8c43b39d6417b1728c9faa874447e9f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReverseEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicInverseCopyEntryWork

@[expose] public section

/-! Complete ordinary monic-Q coefficient input to a computed persistent
reciprocal prefix. Reversal, Newton reciprocal and copy-back all execute.
This is preparation for the general modular-sum RAM frontend, not that
whole frontend or a source-rate theorem. -/
noncomputable section
namespace NLAFFTClientBatchedMonicReciprocalExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree
open NLAFFTClientBatchedMonicReciprocalData NLAFFTClientBatchedMonicReciprocalSetup
open NLAFFTClientBatchedMonicReverseEntry NLAFFTClientBatchedMonicReciprocalEntry NLAFFTClientBatchedMonicInverseCopyEntry

def monicProgram (K : ℕ) : Program :=
  sequenceProgram reverseEntry (sequenceProgram (reciprocalEntry K) copyEntry)

def monicClock (K n : ℕ) : ℕ :=
  NLAFFTClientBatchedModularReciprocalMachine.clock K (n+1) (n-1)+11*(n+1)+19*(n-1)+62

theorem monicProgram_correct (K : ℕ) (hK : 32 ≤ K) (n source arena : ℕ) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=n) (s : MachineState) (hpc : s.pc=0)
    (hn : s.indices 0=n) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hSeparate : source+2*(n+1) ≤ arena)
    (hWords : ∀ i<n+1,readComplex s.memory source i=Q.coeff i) :
    ∃ ticks t,execute (monicProgram K) ticks s=some t ∧ Halted (monicProgram K) t ∧
      ticks ≤ monicClock K n ∧ t.indices 17=arena ∧ t.indices 1026=workBase n arena ∧
      arena+2*(n-1) ≤ t.indices 1026 ∧
      (∀ i<n-1,readComplex t.memory (t.indices 17) i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z<arena ∨ endAddress K n arena ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,ha,ca,ua,ma,ia,ra⟩:=
    reverseEntry_correct n source arena Q hQ hDegree s hpc hn hSource hArena hSeparate hWords
  have ca0 : Cached n source arena {a with pc:=0} :=
    cached_transfer n source arena a {a with pc:=0} ca (fun _ _=>rfl)
  obtain ⟨tc,b,eb,hb,cc,cb,pb,wb,ub,mb,ib,rb⟩:=
    reciprocalEntry_correct K hK n source arena Q hQ hDegree {a with pc:=0} rfl ca0 ua
  have cb0 : Cached n source arena {b with pc:=0} :=
    cached_transfer n source arena b {b with pc:=0} cb (fun _ _=>rfl)
  obtain ⟨tx,c,ec,hc,cx,c17,c1026,uc,mc,ic,rc⟩:=
    copyEntry_correct n source arena Q {b with pc:=0} rfl cb0 pb wb ub
  let b':=relocateState (reciprocalEntry K).length c
  have hPair:=execute_sequence (reciprocalEntry K) copyEntry {a with pc:=0} b c tc tx eb hb ec
  have hb' : Halted (sequenceProgram (reciprocalEntry K) copyEntry) b' := halted_sequence _ _ c hc
  let t:=relocateState reverseEntry.length b'
  have he:=execute_sequence reverseEntry (sequenceProgram (reciprocalEntry K) copyEntry)
    s a b' (11*(n+1)+22) (tc+1+tx) ea ha hPair
  have ht : Halted (monicProgram K) t := halted_sequence _ _ b' hb'
  have heWork : workBase n arena ≤ endAddress K n arena := by
    dsimp only [endAddress]
    omega
  have haRev : arena ≤ reversedBase n arena := by dsimp only [reversedBase];omega
  have haWork : arena ≤ workBase n arena := by dsimp only [workBase,reversedBase];omega
  refine ⟨(11*(n+1)+22)+1+(tc+1+tx),t,he,ht,?_,c17,c1026,?_,?_,?_,?_,?_⟩
  · dsimp only [monicClock]
    omega
  · exact (inverse_before_work n arena).trans_eq c1026.symm
  · intro i hi
    change readComplex c.memory (c.indices 17) i=_
    rw [c17]
    exact uc i hi
  · intro z hz
    have hCopy : z<arena ∨ arena+2*(n-1) ≤ z := by
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr ((inverse_before_work n arena).trans (heWork.trans h))
    have hReciprocal : z<workBase n arena ∨ endAddress K n arena ≤ z := by
      rcases hz with h | h
      · exact Or.inl (lt_of_lt_of_le h haWork)
      · exact Or.inr h
    have hReverse : z<reversedBase n arena ∨ workBase n arena ≤ z := by
      rcases hz with h | h
      · exact Or.inl (lt_of_lt_of_le h haRev)
      · exact Or.inr (heWork.trans h)
    exact (mc z hCopy).trans ((mb z hReciprocal).trans (ma z hReverse))
  · intro i hi
    exact (ic i hi).trans ((ib i hi).trans (ia i hi))
  · intro i hi
    exact (rc i hi).trans ((rb i hi).trans (ra i hi))

end NLAFFTClientBatchedMonicReciprocalExecution

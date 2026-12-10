module

/- Attributed source port of BatchedGeneralQMonicEntryWork; original pinned source SHA256 607debb24e295706be1daccfdd08149b7dfa051982a9e11bc5682439b49b190e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQMonicEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationSetup NLAPolynomialDegree

def monicEntry (K : ℕ) : Program:=sequenceProgram (program monicAssignments)
  (NLAFFTClientBatchedMonicReciprocalExecution.monicProgram K)

theorem monicEntry_correct (K : ℕ) (hK : 32 ≤ K) (n width qsource vsource base : ℕ)
    (Q : Polynomial ℂ) (hQ : Q.Monic) (hDegree : Q.natDegree=n)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached n width qsource vsource base s)
    (hSeparate : qsource+2*(n+1) ≤ base)
    (hWords : ∀ i<n+1,readComplex s.memory qsource i=Q.coeff i) :
    ∃ ticks t,execute (monicEntry K) ticks s=some t ∧ Halted (monicEntry K) t ∧
      ticks ≤ NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n+4 ∧
      Cached n width qsource vsource base t ∧
      (∀ i<n-1,readComplex t.memory (monicBase n width base) i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z<monicBase n width base ∨
        NLAFFTClientBatchedMonicReciprocalData.endAddress K n (monicBase n width base) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28430 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run monicAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct monicAssignments s hpc
  obtain ⟨a0,a15,a17⟩:=monic_values n width qsource vsource base s hc
  obtain ⟨tt,b,eb,hb,ct,b17,_b1026,_sep,ub,mb,ib,rb⟩:=
    NLAFFTClientBatchedMonicReciprocalExecution.monicProgram_correct K hK n qsource (monicBase n width base)
      Q hQ hDegree {a with pc:=0} rfl a0 a15 a17
      (hSeparate.trans (base_before_monic n width base)) (by simpa only [a,run_memory] using hWords)
  have ca : Cached n width qsource vsource base a:=
    cached_transfer n width qsource vsource base s a hc
      (setting_high monicAssignments (Or.inl rfl) s)
  have cb : Cached n width qsource vsource base b:=
    cached_transfer n width qsource vsource base a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program monicAssignments).length b
  have he:=execute_sequence (program monicAssignments) (NLAFFTClientBatchedMonicReciprocalExecution.monicProgram K)
    s a b 3 tt (by simpa only [monic_length] using ea) ha eb
  have ht : Halted (monicEntry K) t:=halted_sequence _ _ b hb
  have cb' : Cached n width qsource vsource base t:=
    cached_transfer n width qsource vsource base b t cb (fun _ _=>rfl)
  refine ⟨3+1+tt,t,he,ht,by omega,cb',?_,?_,?_,?_⟩
  · simpa only [t,relocateState,b17] using ub
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory monicAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setting_high monicAssignments (Or.inl rfl) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals monicAssignments s) i)

end NLAFFTClientBatchedGeneralQMonicEntry

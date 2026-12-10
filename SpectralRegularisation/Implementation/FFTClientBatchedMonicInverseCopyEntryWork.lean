module

/- Attributed source port of BatchedMonicInverseCopyEntryWork; original pinned source SHA256 08fc974b34db2070f36177fd69bbc0cc37a13d96349d5860a647f2f1ccb764fe. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Actual copy-back of the computed inverse prefix before scratch reuse.
The scalar pad-copy caller permits the source AFTER its destination. No
copy or preservation premise is imposed by the future raw-Q endpoint. -/
noncomputable section
namespace NLAFFTClientBatchedMonicInverseCopyEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedMonicReciprocalData NLAFFTClientBatchedMonicReciprocalSetup NLAPolynomialDegree

def copyEntry : Program := sequenceProgram (program copyAssignments) NLAPolynomialPadCopy.padCopyProgram

theorem copyEntry_correct (n source arena : ℕ) (Q : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached n source arena s)
    (hP : s.indices 1024=precision n) (hWork : s.indices 1026=workBase n arena)
    (hWords : ∀ i<n-1,readComplex s.memory (temporaryBase n arena) i=
      (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) :
    ∃ ticks t,execute copyEntry ticks s=some t ∧ Halted copyEntry t ∧
      ticks ≤ 19*(n-1)+33 ∧ t.indices 17=arena ∧ t.indices 1026=workBase n arena ∧
      (∀ i<n-1,readComplex t.memory arena i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z<arena ∨ arena+2*(n-1) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run copyAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct copyAssignments s hpc
  obtain ⟨a0,a1,a16,a17⟩:=copy_values n source arena s hc hP
  obtain ⟨tt,b,eb,hb,_pb,out,ct⟩:=NLAPolynomialPadCopy.padCopyProgram_correct
    (n-1) (n-1) (temporaryBase n arena) arena
      (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)) le_rfl
      (Or.inr (Or.inl (inverse_before_temporary n arena))) {a with pc:=0}
      rfl a0 a1 a16 a17 (by simpa only [a,run_memory] using hWords)
  have a1026 : a.indices 1026=s.indices 1026 := by
    apply run_index_outside
    simp [copyAssignments,destination]
  have b1026 : b.indices 1026=workBase n arena :=
    (out.indices 1026 (by decide)).trans (a1026.trans hWork)
  let t:=relocateState (program copyAssignments).length b
  have he:=execute_sequence (program copyAssignments) NLAPolynomialPadCopy.padCopyProgram
    s a b 5 tt (by simpa only [copy_length] using ea) ha eb
  have ht : Halted copyEntry t := halted_sequence _ _ b hb
  refine ⟨5+1+tt,t,he,ht,by omega,out.destinationBase,b1026,?_,?_,?_,?_⟩
  · intro i hi
    have h:=out.coefficients i hi
    rw [NLANewtonReciprocal.truncate_eq_self (n-1) _
      (NLANewtonDivisionAlgebra.inverseAt_degree Q.reverse (n-1))] at h
    exact h
  · intro z hz
    exact (out.memory z hz).trans (congrFun (run_memory copyAssignments s) z)
  · intro i hi
    exact (out.indices i (by omega)).trans (copy_high s i (by omega))
  · intro i hi
    exact (out.registers i (by omega)).trans (congrFun (run_reals copyAssignments s) i)

end NLAFFTClientBatchedMonicInverseCopyEntry

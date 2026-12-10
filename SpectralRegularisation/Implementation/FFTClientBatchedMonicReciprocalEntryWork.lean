module

/- Attributed source port of BatchedMonicReciprocalEntryWork; original pinned source SHA256 8a6efe450c93ec9b0d530f7ef22fbabff312f78d9937948136615b4a54be8c83. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Internal reciprocal stage. The preceding executed reversal will supply
the local coefficient postcondition; no such table will be a premise of the
final raw-Q frontend. Concrete scratch endpoints are retained for reuse. -/
noncomputable section
namespace NLAFFTClientBatchedMonicReciprocalEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedMonicReciprocalData NLAFFTClientBatchedMonicReciprocalSetup NLAPolynomialDegree

def reciprocalEntry (K : ℕ) : Program := sequenceProgram (program reciprocalAssignments)
  (NLAFFTClientBatchedModularReciprocalMachine.program K)

theorem reciprocalEntry_correct (K : ℕ) (hK : 32 ≤ K) (n source arena : ℕ)
    (Q : Polynomial ℂ) (hQ : Q.Monic) (hDegree : Q.natDegree=n)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached n source arena s)
    (hWords : ∀ i<n+1,readComplex s.memory (reversedBase n arena) i=Q.reverse.coeff i) :
    ∃ ticks t,execute (reciprocalEntry K) ticks s=some t ∧ Halted (reciprocalEntry K) t ∧
      ticks ≤ NLAFFTClientBatchedModularReciprocalMachine.clock K (n+1) (n-1)+5 ∧
      Cached n source arena t ∧ t.indices 1024=precision n ∧ t.indices 1026=workBase n arena ∧
      (∀ i<n-1,readComplex t.memory (temporaryBase n arena) i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z<workBase n arena ∨ endAddress K n arena ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run reciprocalAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct reciprocalAssignments s hpc
  obtain ⟨a1040,a1041,a1042,a1026⟩:=reciprocal_values n source arena s hc
  obtain ⟨tt,b,eb,hb,ct,pb,wb,values,mb,ib,rb⟩:=
    NLAFFTClientBatchedModularReciprocalMachine.program_correct K hK (n+1) (n-1)
      (reversedBase n arena) (workBase n arena) Q.reverse (reverse_degree n Q hDegree)
      (reverse_constant_ne_zero Q hQ) le_rfl {a with pc:=0} rfl a1041 a1042 a1040 a1026
      (by simpa only [a,run_memory] using hWords)
  have ca : Cached n source arena {a with pc:=0} := by
    apply cached_transfer n source arena s {a with pc:=0} hc
    intro i hi
    change (run reciprocalAssignments s).indices i=s.indices i
    exact reciprocal_high s i hi
  have cb : Cached n source arena b := cached_transfer n source arena {a with pc:=0} b ca
    (fun i hi=>ib i (by omega))
  let t:=relocateState (program reciprocalAssignments).length b
  have he:=execute_sequence (program reciprocalAssignments) (NLAFFTClientBatchedModularReciprocalMachine.program K)
    s a b 4 tt (by simpa only [reciprocal_length] using ea) ha eb
  have ht : Halted (reciprocalEntry K) t := halted_sequence _ _ b hb
  have hcT : Cached n source arena t := cached_transfer n source arena b t cb (fun _ _=>rfl)
  refine ⟨4+1+tt,t,he,ht,by omega,hcT,pb,wb,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,temporaryBase,precision] using values
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory reciprocalAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (reciprocal_high s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals reciprocalAssignments s) i)

end NLAFFTClientBatchedMonicReciprocalEntry

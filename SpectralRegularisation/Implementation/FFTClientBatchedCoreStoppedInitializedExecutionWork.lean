module

/- Attributed source port of BatchedCoreStoppedInitializedExecutionWork; original pinned source SHA256 7606722afb150547a378884ccb5ad593c812956d222e985aedcecb19e8423c55. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedInitializedSourceWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreInputStateWork

@[expose] public section

/-! Actual accumulator initialization is executed before the stopped core.
The ordinary source arrays and arbitrary old output words are inputs; the
final result is not conditional on a prezeroed accumulator. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedInitializedExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryStageSequence NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreStoppedZeroSetup NLAFFTClientBatchedCoreStoppedZeroExecution
open NLAFFTClientBatchedCoreStoppedInitializedSource NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def initializedProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (program rootAssignments)
    (sequenceProgram zeroProgram (sequenceProgram (program restoreAssignments) (stoppedProgram K scheme)))

theorem initializedProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (v : RootStorage L)
    (depth : ℕ) (hDepth : L.halfPrecision=2^depth) (s : MachineState)
    (hp : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute (initializedProgram K scheme) ticks s=some t ∧
      Halted (initializedProgram K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedCoreStoppedRoot.rootClock K q R L depth+
        L.beta*(8*L.outputCount+41)+106 ∧ RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          (sourcePackedLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run rootAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct rootAssignments s hp
  have hLen : rootAssignments.length=32 := by decide
  have hc : RootCached L {a with pc:=0} :=
    NLAFFTClientBatchedCoreStoppedZeroSetup.cache_transfer L a {a with pc:=0} (root_values L s hi) (fun _ _=>rfl)
  obtain ⟨tz,b,ez,hz,cz,cb,zb,mb,ib,rb⟩:=zeroProgram_correct L {a with pc:=0} rfl hc
  let c:=run restoreAssignments {b with pc:=0}
  obtain ⟨ec,hcStop,_pc⟩:=program_correct restoreAssignments {b with pc:=0} rfl
  have cb0 : RootCached L {b with pc:=0} :=
    NLAFFTClientBatchedCoreStoppedZeroSetup.cache_transfer L b {b with pc:=0} cb (fun _ _=>rfl)
  obtain ⟨tr,d,er,hr,_pd,cr,cd,ud,md,id,rd⟩:=
    NLAFFTClientBatchedCoreStoppedRoot.stoppedProgram_correct K scheme hK hq L v depth hDepth
      {c with pc:=0} rfl (NLAFFTClientBatchedCoreInputState.core_inputs_pc L c
        (restore_inputs L {b with pc:=0} cb0) 0)
  have hRest:=execute_sequence (program restoreAssignments) (stoppedProgram K scheme)
    {b with pc:=0} c d 15 tr (by simpa only [assignment_lengths.2] using ec) hcStop er
  let d':=relocateState (program restoreAssignments).length d
  have hd' : Halted (sequenceProgram (program restoreAssignments) (stoppedProgram K scheme)) d' :=
    halted_sequence _ _ d hr
  have hZero:=execute_sequence zeroProgram (sequenceProgram (program restoreAssignments) (stoppedProgram K scheme))
    {a with pc:=0} b d' tz (15+1+tr) ez hz hRest
  let b':=relocateState zeroProgram.length d'
  have hb' : Halted (sequenceProgram zeroProgram
      (sequenceProgram (program restoreAssignments) (stoppedProgram K scheme))) b' := halted_sequence _ _ d' hd'
  have hAll:=execute_sequence (program rootAssignments)
    (sequenceProgram zeroProgram (sequenceProgram (program restoreAssignments) (stoppedProgram K scheme)))
      s a b' 32 (tz+1+(15+1+tr)) (by simpa only [hLen] using ea) ha hZero
  let t:=relocateState (program rootAssignments).length b'
  have ht : Halted (initializedProgram K scheme) t := halted_sequence _ _ b' hb'
  have hMemC : c.memory=b.memory := run_memory restoreAssignments {b with pc:=0}
  have hPrefixC : ∀ z,z<L.buffer → c.memory z=s.memory z := by
    intro z hz
    rw [hMemC,mb z (Or.inl (lt_of_lt_of_le hz (buffer_before_output L v)))]
    exact congrFun (run_memory rootAssignments s) z
  have cdT : RootCached L t := NLAFFTClientBatchedCoreStoppedZeroSetup.cache_transfer L d t cd (fun _ _=>rfl)
  refine ⟨32+1+(tz+1+(15+1+tr)),t,hAll,ht,by omega,cdT,?_,?_,?_,?_⟩
  · intro col k hk
    have h:=ud col k hk
    have hz0 : NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L c.memory col.val k=0 := by
      rw [hMemC]
      exact zb col.val col.isLt k hk
    rw [hz0,zero_add,packed_prefix L v s.memory c.memory hPrefixC col] at h
    exact h
  · intro z hz
    exact (md z hz).trans (hPrefixC z hz)
  · intro i his
    exact (id i his).trans (((setup_high {b with pc:=0} i (by omega)).2).trans
      ((ib i his).trans (by
        change (run rootAssignments s).indices i=s.indices i
        apply run_index_outside
        intro a ha
        have hw : ∀ a∈rootAssignments,destination a<27000 := by simp [rootAssignments,destination]
        have hd:=hw a ha
        omega)))
  · intro i his
    exact (rd i his).trans ((congrFun (run_reals restoreAssignments {b with pc:=0}) i).trans
      ((rb i his).trans (congrFun (run_reals rootAssignments s) i)))

end NLAFFTClientBatchedCoreStoppedInitializedExecution

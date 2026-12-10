module

/- Attributed source port of BatchedGeneralQReverseRowsEntryWork; original pinned source SHA256 a31e5dbc7c9ba902ab039911d13538250d32d7c307e8da30e2bac2305ed585df. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQReverseRowsEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationSetup

def reverseRowsEntry : Program:=sequenceProgram (program setupAssignments)
  NLABatchedRowReverseProgram.rowReverseProgram

theorem reverseRowsEntry_correct (n width qsource vsource base : ℕ)
    (s : MachineState) (hpc : s.pc=0)
    (hn : s.indices 0=n) (hw : s.indices 1=width)
    (hq : s.indices 15=qsource) (hv : s.indices 16=vsource) (hb : s.indices 17=base)
    (hSeparate : vsource+2*(width*n) ≤ base) :
    ∃ ticks t,execute reverseRowsEntry ticks s=some t ∧ Halted reverseRowsEntry t ∧
      ticks ≤ width*(11*n+17)+48 ∧ Cached n width qsource vsource base t ∧
      NLAFFTClientBatchedRowReverseData.Reversed s.memory t.memory vsource base width n ∧
      (∀ z,z<base ∨ monicBase n width base ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28430 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run setupAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct setupAssignments s hpc
  obtain ⟨ca,a0,a1,a15,a16⟩:=setup_values n width qsource vsource base s hn hw hq hv hb
  obtain ⟨tt,b,eb,hb,_pb,ct,ub,_b0,_b1,_b15,_b16,mb,ib,rb⟩:=
    NLAFFTClientBatchedRowReverseExecution.rowReverseProgram_correct width n vsource base {a with pc:=0}
      rfl a0 a1 a15 a16 (Or.inl (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hSeparate))
  have cb : Cached n width qsource vsource base b :=
    cached_transfer n width qsource vsource base a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program setupAssignments).length b
  have he:=execute_sequence (program setupAssignments) NLABatchedRowReverseProgram.rowReverseProgram
    s a b 27 tt (by simpa only [setup_length] using ea) ha eb
  have ht : Halted reverseRowsEntry t:=halted_sequence _ _ b hb
  have cb' : Cached n width qsource vsource base t:=
    cached_transfer n width qsource vsource base b t cb (fun _ _=>rfl)
  refine ⟨27+1+tt,t,he,ht,by omega,cb',?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory] using ub
  · intro z hz
    exact (mb z (by simpa only [monicBase,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hz)).trans
      (congrFun (run_memory setupAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setup_high s i hi)
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals setupAssignments s) i)

end NLAFFTClientBatchedGeneralQReverseRowsEntry

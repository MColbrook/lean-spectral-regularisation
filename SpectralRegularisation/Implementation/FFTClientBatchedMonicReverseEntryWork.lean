module

/- Attributed source port of BatchedMonicReverseEntryWork; original pinned source SHA256 7671451756b30a0e0169b827c1a3e029f01e26315e2b24c2a3f2b508388954bf. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalSetupWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedMonicReverseEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedMonicReciprocalData NLAFFTClientBatchedMonicReciprocalSetup NLAPolynomialDegree

def reverseEntry : Program := sequenceProgram (program setupAssignments)
  NLAPolynomialReverseMachine.reverseProgram

theorem reverseEntry_correct (n source arena : ℕ) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=n) (s : MachineState) (hpc : s.pc=0)
    (hn : s.indices 0=n) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hSeparate : source+2*(n+1) ≤ arena)
    (hWords : ∀ i<n+1,readComplex s.memory source i=Q.coeff i) :
    ∃ t,execute reverseEntry (11*(n+1)+22) s=some t ∧ Halted reverseEntry t ∧
      Cached n source arena t ∧
      (∀ i<n+1,readComplex t.memory (reversedBase n arena) i=Q.reverse.coeff i) ∧
      (∀ z,z<reversedBase n arena ∨ workBase n arena ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run setupAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct setupAssignments s hpc
  obtain ⟨ca,a0,a15,a16⟩:=setup_values n source arena s hn hSource hArena
  have hd : Disjoint (Set.Ico source (source+2*(n+1)))
      (Set.Ico (reversedBase n arena) (workBase n arena)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h:=source_before_reverse n source arena hSeparate
    have hx':=hx.2
    have hy':=hy.1
    omega
  obtain ⟨b,eb,hb,_pb,out⟩:=NLAPolynomialReverseMachine.reverseProgram_correct
    (n+1) source (reversedBase n arena) Q {a with pc:=0}
      hd rfl a0 a15 a16 (by simpa only [a,run_memory] using hWords)
  have ca0 : Cached n source arena {a with pc:=0} :=
    cached_transfer n source arena a {a with pc:=0} ca (fun _ _=>rfl)
  have cb : Cached n source arena b :=
    cached_transfer n source arena {a with pc:=0} b ca0
      (fun i hi=>out.indices i (by omega))
  let t:=relocateState (program setupAssignments).length b
  have he:=execute_sequence (program setupAssignments) NLAPolynomialReverseMachine.reverseProgram
    s a b 14 (11*(n+1)+7) (by simpa only [setup_length] using ea) ha eb
  have ht : Halted reverseEntry t := halted_sequence _ _ b hb
  have ct : Cached n source arena t := cached_transfer n source arena b t cb (fun _ _=>rfl)
  have hTime : 14+1+(11*(n+1)+7)=11*(n+1)+22 := by omega
  rw [hTime] at he
  refine ⟨t,he,ht,ct,?_,?_,?_,?_⟩
  · intro i hi
    have h:=out.coefficients i hi
    simpa only [t,relocateState,Nat.add_sub_cancel_right,reverse_table_eq n Q hQ hDegree] using h
  · intro z hz
    exact (out.memory z hz).trans (congrFun (run_memory setupAssignments s) z)
  · intro i hi
    exact (out.indices i (by omega)).trans (setup_high s i hi)
  · intro i hi
    exact (out.registers i (by omega)).trans (congrFun (run_reals setupAssignments s) i)

end NLAFFTClientBatchedMonicReverseEntry

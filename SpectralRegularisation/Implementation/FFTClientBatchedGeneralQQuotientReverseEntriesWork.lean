module

/- Attributed source port of BatchedGeneralQQuotientReverseEntriesWork; original pinned source SHA256 4e33bf2cec6dc7e89176359a65a4ebce8d3568b1a718415e27be4848cd9d86f9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientReverseEntries
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup

def leftEntry : Program:=sequenceProgram (program setupAssignments) NLABatchedRowReverseProgram.rowReverseProgram
def rightEntry : Program:=sequenceProgram (program rightAssignments) NLABatchedRowReverseProgram.rowReverseProgram

theorem setup_execute (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s) :
    ∃ a,execute (program setupAssignments) 23 s=some a ∧ Halted (program setupAssignments) a ∧
      Cached L a ∧ a.indices 0=L.width ∧ a.indices 1=L.n ∧
      a.indices 15=L.usource ∧ a.indices 16=L.base ∧ a.memory=s.memory ∧
      (∀ i,29000 ≤ i → a.indices i=s.indices i) ∧ a.registers=s.registers := by
  obtain ⟨ea,ha,_⟩:=program_correct setupAssignments s hp
  obtain ⟨ca,a0,a1,a15,a16⟩:=setup_values L s hi
  exact ⟨run setupAssignments s,by simpa only [setup_length] using ea,ha,ca,a0,a1,a15,a16,
    run_memory setupAssignments s,setup_high s,run_reals setupAssignments s⟩

theorem leftEntry_correct (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hU : L.usource+2*(L.width*L.n) ≤ L.base) :
    ∃ ticks t,execute leftEntry ticks s=some t ∧ Halted leftEntry t ∧
      ticks ≤ L.width*(11*L.n+17)+44 ∧ Cached L t ∧
      NLAFFTClientBatchedRowReverseData.Reversed s.memory t.memory L.usource L.base L.width L.n ∧
      (∀ z,z<L.base ∨ L.base+2*(L.width*L.n) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,29000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,ha,ca,a0,a1,a15,a16,am,ai,ar⟩:=setup_execute L s hp hi
  obtain ⟨tt,b,eb,hb,_bp,ct,rows,_b0,_b1,_b15,_b16,mb,ib,rb⟩:=
    NLAFFTClientBatchedRowReverseExecution.rowReverseProgram_correct L.width L.n L.usource L.base
      {a with pc:=0} rfl a0 a1 a15 a16
      (Or.inl (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hU))
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program setupAssignments).length b
  have he:=execute_sequence (program setupAssignments) NLABatchedRowReverseProgram.rowReverseProgram
    s a b 23 tt ea ha eb
  have ht : Halted leftEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨23+1+tt,t,he,ht,by omega,cbt,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,am] using rows
  · intro z hz
    exact (mb z (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hz)).trans (congrFun am z)
  · intro i hi
    exact (ib i (by omega)).trans (ai i hi)
  · intro i hi
    exact (rb i hi).trans (congrFun ar i)

theorem rightEntry_correct (L : Layout) (s : MachineState) (hp : s.pc=0) (hc : Cached L s)
    (hW : L.wsource+2*(L.rhs*L.n) ≤ L.base) :
    ∃ ticks t,execute rightEntry ticks s=some t ∧ Halted rightEntry t ∧
      ticks ≤ L.rhs*(11*L.n+17)+25 ∧ Cached L t ∧
      NLAFFTClientBatchedRowReverseData.Reversed s.memory t.memory L.wsource (reversedRight L) L.rhs L.n ∧
      (∀ z,z<reversedRight L ∨ reversedRight L+2*(L.rhs*L.n) ≤ z → t.memory z=s.memory z) ∧
      (∀ i,29000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run rightAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct rightAssignments s hp
  obtain ⟨a0,a1,a15,a16⟩:=right_values L s hc
  obtain ⟨tt,b,eb,hb,_bp,ct,rows,_b0,_b1,_b15,_b16,mb,ib,rb⟩:=
    NLAFFTClientBatchedRowReverseExecution.rowReverseProgram_correct L.rhs L.n L.wsource (reversedRight L)
      {a with pc:=0} rfl a0 a1 a15 a16
      (Or.inl (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hW.trans (base_before_right L)))
  have ca : Cached L a:=cached_transfer L s a hc (setting_high rightAssignments (Or.inl rfl) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program rightAssignments).length b
  have he:=execute_sequence (program rightAssignments) NLABatchedRowReverseProgram.rowReverseProgram
    s a b 4 tt (by simpa only [right_length] using ea) ha eb
  have ht : Halted rightEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨4+1+tt,t,he,ht,by omega,cbt,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory] using rows
  · intro z hz
    exact (mb z (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hz)).trans
      (congrFun (run_memory rightAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setting_high rightAssignments (Or.inl rfl) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals rightAssignments s) i)

end NLAFFTClientBatchedGeneralQQuotientReverseEntries

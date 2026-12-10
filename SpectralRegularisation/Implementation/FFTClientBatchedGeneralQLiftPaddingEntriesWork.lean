module

/- Attributed source port of BatchedGeneralQLiftPaddingEntriesWork; original pinned source SHA256 3161ae941cc6aa681efc14592d2a07f2f4f143c52a93670b29c140ee89beb88d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftPaddingEntries
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftSetup NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView

def leftEntry : Program:=sequenceProgram (program setupAssignments) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram
def rightEntry : Program:=sequenceProgram (program rightAssignments) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram

theorem setup_execute (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ a,execute (program setupAssignments) 33 s=some a ∧ Halted (program setupAssignments) a ∧
      Cached L a ∧ a.indices 0=L.width ∧ a.indices 1=truncation L.n ∧
      a.indices 2=order L.n ∧ a.indices 3=gap L.n ∧ a.indices 15=L.left ∧ a.indices 16=leftBase L ∧
      a.memory=s.memory ∧ (∀ i,28700 ≤ i → a.indices i=s.indices i) ∧ a.registers=s.registers := by
  obtain ⟨ea,ha,_pa⟩:=program_correct setupAssignments s hpc
  obtain ⟨ca,a0,a1,a2,a3,a15,a16⟩:=setup_values L s hi
  refine ⟨run setupAssignments s,?_,ha,ca,a0,a1,a2,a3,a15,a16,run_memory setupAssignments s,
    setup_high s,run_reals setupAssignments s⟩
  simpa only [setup_length] using ea

theorem leftEntry_correct (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s)
    (hV : L.left+2*(L.width*(L.n-1)) ≤ L.base) :
    ∃ ticks t,execute leftEntry ticks s=some t ∧ Halted leftEntry t ∧
      ticks ≤ L.width*(8*order L.n+12*truncation L.n+41)+94 ∧ Cached L t ∧
      Rows t.memory (leftBase L) L.width (order L.n)
        (fun row=>Polynomial.X^(gap L.n)*rowPolynomial s.memory L.left (truncation L.n) row) ∧
      (∀ z,z<leftBase L ∨ leftBase L+2*order L.n*L.width ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,ha,ca,a0,a1,a2,a3,a15,a16,am,ai,ar⟩:=setup_execute L s hpc hi
  obtain ⟨tt,b,eb,hb,ct,_b0,_b2,_b15,_b16,rows,mb,ib,rb⟩:=
    NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram_correct L.width (truncation L.n) (order L.n)
      (gap L.n) L.left (leftBase L) {a with pc:=0} rfl a0 a1 a2 a3 a15 a16
        (left_padding_separate L hV) (le_of_eq (gap_add L.n))
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program setupAssignments).length b
  have he:=execute_sequence (program setupAssignments) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram
    s a b 33 tt ea ha eb
  have ht : Halted leftEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨33+1+tt,t,he,ht,by omega,cbt,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,am] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun am z)
  · intro i hi
    exact (ib i (by omega)).trans (ai i hi)
  · intro i hi
    exact (rb i hi).trans (congrFun ar i)

theorem rightEntry_correct (L : Layout) (s : MachineState) (hpc : s.pc=0) (hc : Cached L s)
    (hW : L.right+2*(L.rhs*L.n) ≤ L.base) :
    ∃ ticks t,execute rightEntry ticks s=some t ∧ Halted rightEntry t ∧
      ticks ≤ L.rhs*(8*order L.n+12*L.n+41)+67 ∧ Cached L t ∧
      Rows t.memory (rightBase L) L.rhs (order L.n)
        (fun row=>rowPolynomial s.memory L.right L.n row) ∧
      (∀ z,z<rightBase L ∨ rightBase L+2*order L.n*L.rhs ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run rightAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct rightAssignments s hpc
  obtain ⟨a0,a1,a2,a3,a15,a16⟩:=right_values L s hc
  obtain ⟨tt,b,eb,hb,ct,_b0,_b2,_b15,_b16,rows,mb,ib,rb⟩:=
    NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram_correct L.rhs L.n (order L.n)
      0 L.right (rightBase L) {a with pc:=0} rfl a0 a1 a2 a3 a15 a16
        (right_padding_separate L hW) (by simpa only [Nat.zero_add] using weight_count_le L.n)
  have ca : Cached L a:=cached_transfer L s a hc (setting_high rightAssignments (Or.inl rfl) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program rightAssignments).length b
  have he:=execute_sequence (program rightAssignments) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram
    s a b 6 tt (by simpa only [right_length] using ea) ha eb
  have ht : Halted rightEntry t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨6+1+tt,t,he,ht,by omega,cbt,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory,pow_zero,one_mul] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory rightAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setting_high rightAssignments (Or.inl rfl) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals rightAssignments s) i)

end NLAFFTClientBatchedGeneralQLiftPaddingEntries

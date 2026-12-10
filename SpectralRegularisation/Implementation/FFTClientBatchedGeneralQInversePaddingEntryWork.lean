module

/- Attributed source port of BatchedGeneralQInversePaddingEntryWork; original pinned source SHA256 eaf0f272b8743f1fa60607f28dd7e7c20f4441eed9dd4a60f0add27e5dad7f1c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationSetupWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQInversePaddingEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationSetup NLAPolynomialDegree

def inversePaddingEntry : Program:=sequenceProgram (program paddingAssignments)
  NLAPolynomialPadCopy.padCopyProgram

theorem inversePaddingEntry_correct (n width qsource vsource base : ℕ) (Q : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached n width qsource vsource base s)
    (hWords : ∀ i<n-1,readComplex s.memory (monicBase n width base) i=
      (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) :
    ∃ ticks t,execute inversePaddingEntry ticks s=some t ∧ Halted inversePaddingEntry t ∧
      ticks ≤ 19*n+32 ∧ Cached n width qsource vsource base t ∧
      (∀ i<n,readComplex t.memory (inversePaddedBase n width base) i=
        (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) ∧
      (∀ z,z < inversePaddedBase n width base ∨ inversePaddedBase n width base+2*n ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i,28430 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run paddingAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct paddingAssignments s hpc
  obtain ⟨a0,a1,a16,a17⟩:=padding_values n width qsource vsource base s hc
  obtain ⟨tt,b,eb,hb,_pb,out,ct⟩:=NLAPolynomialPadCopy.padCopyProgram_correct
    n (n-1) (monicBase n width base) (inversePaddedBase n width base)
    (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)) (by omega)
    (Or.inr (Or.inr (inverse_before_padding n width base))) {a with pc:=0} rfl a0 a1 a16 a17
      (by simpa only [a,run_memory] using hWords)
  have ca : Cached n width qsource vsource base a:=cached_transfer n width qsource vsource base s a hc
    (setting_high paddingAssignments (Or.inr (Or.inl rfl)) s)
  have cb : Cached n width qsource vsource base b:=cached_transfer n width qsource vsource base a b ca
    (fun i hi=>out.indices i (by omega))
  let t:=relocateState (program paddingAssignments).length b
  have he:=execute_sequence (program paddingAssignments) NLAPolynomialPadCopy.padCopyProgram
    s a b 4 tt (by simpa only [padding_length] using ea) ha eb
  have ht : Halted inversePaddingEntry t:=halted_sequence _ _ b hb
  have cb' : Cached n width qsource vsource base t:=
    cached_transfer n width qsource vsource base b t cb (fun _ _=>rfl)
  refine ⟨4+1+tt,t,he,ht,by omega,cb',?_,?_,?_,?_⟩
  · intro i hi
    have h:=out.coefficients i hi
    rw [NLANewtonReciprocal.truncate_eq_self (n-1) _
      (NLANewtonDivisionAlgebra.inverseAt_degree Q.reverse (n-1))] at h
    simpa only [t,relocateState] using h
  · intro z hz
    exact (out.memory z hz).trans (congrFun (run_memory paddingAssignments s) z)
  · intro i hi
    exact (out.indices i (by omega)).trans
      (setting_high paddingAssignments (Or.inr (Or.inl rfl)) s i (by omega))
  · intro i hi
    exact (out.registers i (by omega)).trans (congrFun (run_reals paddingAssignments s) i)

end NLAFFTClientBatchedGeneralQInversePaddingEntry

module

/- Attributed source port of BatchedGeneralQLiftCoreEntryWork; original pinned source SHA256 058aaf3840f514db466b9ff07ec4fcc38e79e502a3918944665ea6b3e9fbd630. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftSetupWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftCoreEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftSetup NLAFFTClientBatchedGeneralQLiftAlgebra NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

def coreEntry (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram (program coreAssignments) (NLAFFTClientBatchedCoreArbitraryExecution.arbitraryProgram K scheme)

theorem coreEntry_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (initial : ℕ → ℝ) (s : MachineState) (hpc : s.pc=0) (hc : Cached L s)
    (hU : L.weights+2*(L.width*L.n) ≤ L.base) (hPrefix : ∀ z,z<L.base → s.memory z=initial z)
    (hV : Rows s.memory (leftBase L) L.width (order L.n)
      (fun row=>Polynomial.X^(gap L.n)*rowPolynomial initial L.left (truncation L.n) row))
    (hW : Rows s.memory (rightBase L) L.rhs (order L.n)
      (fun row=>rowPolynomial initial L.right L.n row)) :
    ∃ ticks t,execute (coreEntry K scheme) ticks s=some t ∧ Halted (coreEntry K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedCoreArbitraryExecution.clock K q R (coreLayout L)+16 ∧ Cached L t ∧
      t.indices 15=NLAFFTClientBatchedCoreArbitraryOrderData.finalBase (coreLayout L)
        (NLAFFTClientBatchedCoreArbitraryOrderSelection.precision (coreLayout L)) ∧
      t.indices 16=t.indices 15+2*coreCount L.n*L.rhs ∧
      (∀ col : Fin L.rhs,∀ k<coreCount L.n,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15) (col.val*coreCount L.n+k)=
          (Polynomial.X^(gap L.n)*lowSum L initial col).coeff k) ∧
      (∀ z,z<buffer L → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run coreAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct coreAssignments s hpc
  have ia:=core_values L s hc
  have ia0:=NLAFFTClientBatchedCoreInputState.core_inputs_pc (coreLayout L) a ia 0
  rcases core_storage L hU with ⟨hU',hV',hW'⟩
  obtain ⟨tt,b,eb,hb,ct,b15,b16,values,mb,ib,rb⟩:=
    NLAFFTClientBatchedCoreArbitraryExecution.arbitraryProgram_correct K scheme hK hq (coreLayout L)
      {a with pc:=0} rfl ia0 hU' hV' hW'
  have ca : Cached L a:=cached_transfer L s a hc
    (setting_high coreAssignments (Or.inr (Or.inl rfl)) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program coreAssignments).length b
  have he:=execute_sequence (program coreAssignments) (NLAFFTClientBatchedCoreArbitraryExecution.arbitraryProgram K scheme)
    s a b 15 tt (by simpa only [core_length] using ea) ha eb
  have ht : Halted (coreEntry K scheme) t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨15+1+tt,t,he,ht,by omega,cbt,b15,?_,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,b15,coreLayout] using b16
  · intro col k hk
    have h:=values col k hk
    simp only [a,run_memory] at h
    have hi:=padded_source L initial s.memory hU hPrefix hV hW col
    simpa only [t,relocateState,coreLayout] using h.trans (congrArg (fun p : Polynomial ℂ=>p.coeff k) hi)
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory coreAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans
      (setting_high coreAssignments (Or.inr (Or.inl rfl)) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals coreAssignments s) i)

end NLAFFTClientBatchedGeneralQLiftCoreEntry

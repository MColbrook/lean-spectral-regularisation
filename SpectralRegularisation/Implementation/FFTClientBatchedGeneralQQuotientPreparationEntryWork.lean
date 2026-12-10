module

/- Attributed source port of BatchedGeneralQQuotientPreparationEntryWork; original pinned source SHA256 ff606bf0e9570d4a54526a90e8fe4f7f1309ae875f45f88d57459b9c28f65b55. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientPreparationEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
variable {q R : ℕ}

def preparationEntry (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram (program preparationAssignments)
    (NLAFFTClientBatchedGeneralQPreparationExecution.preparationProgram K scheme)

theorem preparationEntry_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (s : MachineState) (hp : s.pc=0) (hc : Cached L s)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hVS : L.vsource+2*(L.width*L.n) ≤ L.base)
    (hWords : ∀ i<L.n+1,NLAPolynomialDegree.readComplex s.memory L.qsource i=Q.coeff i) :
    ∃ ticks t,execute (preparationEntry K scheme) ticks s=some t ∧ Halted (preparationEntry K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock K q R L.n L.width (preparationBase L)+6 ∧
      Cached L t ∧
      t.indices 15=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L) ∧
      t.indices 16=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L)+2*(L.width*(L.n-1)) ∧
      (∀ row<L.width,∀ k<L.n-1,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15) (row*(L.n-1)+k)=
          (NLAFFTClientBatchedGeneralQPreparationAlgebra.preparedPolynomial L.n L.vsource Q s.memory row).coeff k) ∧
      (∀ z,z<preparationBase L ∨
        NLAFFTClientBatchedGeneralQPreparationExecution.frameEnd K q R L.n L.width (preparationBase L) ≤ z →
          t.memory z=s.memory z) ∧
      (∀ i,29000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run preparationAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct preparationAssignments s hp
  obtain ⟨a0,a1,a15,a16,a17⟩:=preparation_values L s hc
  obtain ⟨tt,b,eb,hb,ct,b15,b16,values,mb,ib,rb⟩:=
    NLAFFTClientBatchedGeneralQPreparationExecution.preparationProgram_correct K scheme hK hq
      L.n L.width L.qsource L.vsource (preparationBase L) Q hQ hDegree {a with pc:=0} rfl
      a0 a1 a15 a16 a17 (hQS.trans (base_before_preparation L)) (hVS.trans (base_before_preparation L))
      (by simpa only [a,run_memory] using hWords)
  have ca : Cached L a:=cached_transfer L s a hc
    (setting_high preparationAssignments (Or.inr (Or.inl rfl)) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program preparationAssignments).length b
  have he:=execute_sequence (program preparationAssignments)
    (NLAFFTClientBatchedGeneralQPreparationExecution.preparationProgram K scheme) s a b 5 tt
      (by simpa only [preparation_length] using ea) ha eb
  have ht : Halted (preparationEntry K scheme) t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨5+1+tt,t,he,ht,by omega,cbt,b15,b16,?_,?_,?_,?_⟩
  · intro row hr k hk
    simpa only [t,relocateState,a,run_memory,b15] using values row hr k hk
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory preparationAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans
      (setting_high preparationAssignments (Or.inr (Or.inl rfl)) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals preparationAssignments s) i)

end NLAFFTClientBatchedGeneralQQuotientPreparationEntry

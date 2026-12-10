module

/- Attributed source port of BatchedGeneralQQuotientLiftEntryWork; original pinned source SHA256 9482fc021b344cca9c8a5ee64e02657f454808665b69c8e866ca11b2eb4215a7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSetupWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientLiftEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
variable {q R : ℕ}

def liftEntry (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram (program liftAssignments) (NLAFFTClientBatchedGeneralQLiftExecution.liftProgram K scheme)

theorem liftEntry_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hp : s.pc=0) (hc : Cached L s)
    (h15 : s.indices 15=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L))
    (h16 : s.indices 16=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L)+2*(L.width*(L.n-1))) :
    ∃ ticks t,execute (liftEntry K scheme) ticks s=some t ∧ Halted (liftEntry K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedGeneralQLiftExecution.liftClock K q R (liftLayout L)+10 ∧ Cached L t ∧
      t.indices 15=NLAFFTClientBatchedGeneralQLiftExecution.resultBase (liftLayout L) ∧
      t.indices 16=t.indices 15+2*NLABatchedGeneralQOrderLift.quotientCount L.n*L.rhs ∧
      (∀ col : Fin L.rhs,∀ k<NLABatchedGeneralQOrderLift.quotientCount L.n,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15)
          (col.val*NLABatchedGeneralQOrderLift.quotientCount L.n+k)=
            (NLAFFTClientBatchedGeneralQLiftAlgebra.quotientModel (liftLayout L) s.memory col).coeff k) ∧
      (∀ z,z<(liftLayout L).base → t.memory z=s.memory z) ∧
      (∀ i,29000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run liftAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct liftAssignments s hp
  have hi:=lift_values L s hc h15 h16
  have hi0 : NLAFFTClientBatchedGeneralQLiftSetup.Inputs (liftLayout L) {a with pc:=0}:=
    ⟨hi.n_eq,hi.width_eq,hi.rhs_eq,hi.weights_eq,hi.left_eq,hi.right_eq,hi.base_eq⟩
  obtain ⟨hU,hV,hW⟩:=lift_storage L
  obtain ⟨tt,b,eb,hb,ct,b15,b16,values,mb,ib,rb⟩:=
    NLAFFTClientBatchedGeneralQLiftExecution.liftProgram_correct K scheme hK hq (liftLayout L)
      {a with pc:=0} rfl hi0 hU hV hW
  have ca : Cached L a:=cached_transfer L s a hc
    (setting_high liftAssignments (Or.inr (Or.inr rfl)) s)
  have cb : Cached L b:=cached_transfer L a b ca (fun i hi=>ib i (by omega))
  let t:=relocateState (program liftAssignments).length b
  have he:=execute_sequence (program liftAssignments) (NLAFFTClientBatchedGeneralQLiftExecution.liftProgram K scheme)
    s a b 9 tt (by simpa only [lift_length] using ea) ha eb
  have ht : Halted (liftEntry K scheme) t:=halted_sequence _ _ b hb
  have cbt : Cached L t:=cached_transfer L b t cb (fun _ _=>rfl)
  refine ⟨9+1+tt,t,he,ht,by omega,cbt,b15,?_,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,b15,liftLayout] using b16
  · intro col k hk
    simpa only [t,relocateState,a,run_memory,liftLayout] using values col k hk
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory liftAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setting_high liftAssignments (Or.inr (Or.inr rfl)) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals liftAssignments s) i)

end NLAFFTClientBatchedGeneralQQuotientLiftEntry

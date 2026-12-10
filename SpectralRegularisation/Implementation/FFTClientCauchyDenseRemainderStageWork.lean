module

/- Attributed source port of CauchyDenseRemainderStageWork; original pinned source SHA256 d3bc195955ab5958e0da3c73e2c9f807c6fd28bacd18d9b2965d41ffaaa2f520. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseProgramWork
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseRemainderStage
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientCauchyDenseProgram
open NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderProductSource
variable {q R : ℕ}

def coreProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
 configuredProgram remainderArguments (NLAFFTClientBatchedGeneralQRemainderExecution.remainderProgram K scheme)

theorem coreProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (Q : Polynomial ℂ) (hQ : Q.Monic) (hDegree : Q.natDegree=n)
 (s : MachineState) (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 (hWords : ∀ i,i<n+1 → NLAPolynomialDegree.readComplex s.memory (nodePolynomial n w r base) i=Q.coeff i) :
 let L:=remainderLayout n w r base
 ∃ ticks t,execute (coreProgram K scheme) ticks s=some t ∧ Halted (coreProgram K scheme) t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 9+NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R L ∧
 t.indices 0=r ∧ t.indices 2=count L ∧ t.indices 15=NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L ∧
 t.indices 16=NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L+2*(r*count L) ∧
 (∀ row : Fin r,rowPolynomial t.memory (NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L) (count L) row.val=
  remainderPolynomial L Q s.memory row) ∧
 (∀ x,x<stageArena n w r base → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let L:=remainderLayout n w r base
 let m:=run remainderArguments s
 have ham : remainderArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached remainderArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m2,m15,m16,m17,m18,m19⟩:=remainderArguments_values n w r a b U V B output base s h
 have hi : NLAFFTClientBatchedGeneralQQuotientSetup.Inputs L {m with pc:=0} := ⟨m0,m1,m2,m15,m16,m17,m18,m19⟩
 obtain ⟨hQS,hUS,hVS,hWS⟩:=remainder_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,ht,t0,t2,t15,t16,hrows,hm,hindices,hreals⟩:=
  NLAFFTClientBatchedGeneralQRemainderExecution.remainderProgram_correct K scheme hK hq L Q hQ hDegree
   {m with pc:=0} rfl hi hQS hUS hVS hWS (by intro i hi;simpa only [L,remainderLayout,m,run_memory] using hWords i hi)
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hindices i (by omega))
 let z:=relocateState (program remainderArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute remainderArguments (NLAFFTClientBatchedGeneralQRemainderExecution.remainderProgram K scheme) s t hp ticks he
 have hhAll:=configured_halted remainderArguments (NLAFFTClientBatchedGeneralQRemainderExecution.remainderProgram K scheme) t hh
 refine ⟨8+1+ticks,z,heAll,hhAll,cz,?_,t0,t2,t15,t16,?_,?_,?_,?_⟩
 · simpa only [L] using (Nat.add_le_add_left ht 9)
 · intro row
   simpa only [z,relocated_memory,m,run_memory] using hrows row
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hm x hx
 · intro i hi2
   exact (hindices i (by omega)).trans (arguments_high remainderArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hreals i hi2

end NLAFFTClientCauchyDenseRemainderStage
end

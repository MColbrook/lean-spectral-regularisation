module

/- Attributed source port of BatchedCoreArbitraryExecutionWork; original pinned source SHA256 07cb1726d412425d336abcf2b27207b770981b28db69d2eef585fb7e64b55681. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryCoreEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryCropEntryWork

@[expose] public section

/-! Complete ordinary-word arbitrary-order program. Dyadic size, padding, allocation,
accumulator zeroing, stopped loop and crop are all executed. -/
noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreArbitraryOrderData NLAFFTClientBatchedCoreArbitraryOrderSelection
open NLAFFTClientBatchedCoreArbitraryPadding NLAFFTClientBatchedCoreArbitraryCoreEntry NLAFFTClientBatchedCoreArbitraryCropEntry
open NLAFFTClientBatchedCoreArbitraryOrderIdentity
variable {q R : ℕ}

def arbitraryProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram paddingProgram (sequenceProgram (coreEntry K scheme) cropEntry)

def clock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreStoppedRoot.rootClock K q R (core L (precision L)) (depth L)+
    3*depth L+(L.alpha+L.beta)*(8*precision L+12*L.halfPrecision+41)+
      L.beta*(28*L.outputCount+8*gap L (precision L)+82)+371

private theorem execute_three (P Q T : Program) (s a b c : MachineState) (tp tc tx : ℕ)
    (ea : execute P tp s=some a) (ha : Halted P a)
    (eb : execute Q tc {a with pc:=0}=some b) (hb : Halted Q b)
    (ec : execute T tx {b with pc:=0}=some c) (hc : Halted T c) :
    ∃ t,execute (sequenceProgram P (sequenceProgram Q T)) (tp+1+(tc+1+tx)) s=some t ∧
      Halted (sequenceProgram P (sequenceProgram Q T)) t ∧
      t.memory=c.memory ∧ t.indices=c.indices ∧ t.registers=c.registers := by
  let b' := relocateState Q.length c
  have hPair:=execute_sequence Q T {a with pc:=0} b c tc tx eb hb ec
  have hb' : Halted (sequenceProgram Q T) b' := halted_sequence _ _ c hc
  let t:=relocateState P.length b'
  have hAll:=execute_sequence P (sequenceProgram Q T) s a b' tp (tc+1+tx) ea ha hPair
  have ht : Halted (sequenceProgram P (sequenceProgram Q T)) t := halted_sequence _ _ b' hb'
  exact ⟨t,hAll,ht,rfl,rfl,rfl⟩

theorem arbitraryProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute (arbitraryProgram K scheme) ticks s=some t ∧ Halted (arbitraryProgram K scheme) t ∧
      ticks ≤ clock K q R L ∧ t.indices 15=finalBase L (precision L) ∧
      t.indices 16=finalBase L (precision L)+2*L.outputCount*L.beta ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15) (col.val*L.outputCount+k)=
          (resultPolynomial L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨tp,a,ea,ha,cp,ca,hn,hw,hpos,_hu,va,wa,ma,ia,ra⟩:=paddingProgram_correct L s hp hi hV hW
  have ca0 : NLAFFTClientBatchedCoreArbitraryOrderSetup.PaddedCached L (precision L) (depth L) {a with pc:=0} :=
    NLAFFTClientBatchedCoreArbitraryOrderSetup.padded_transfer L (precision L) (depth L) a {a with pc:=0} ca (fun _ _=>rfl)
  obtain ⟨tc,b,eb,hb,cc,cb,pb,ub,mb,ib,rb⟩:=coreEntry_correct K scheme hK hq L
    (precision L) (depth L) rfl hn hw s.memory {a with pc:=0} rfl ca0 hU ma va wa
  have cb0 : NLAFFTClientBatchedCoreStoppedCache.RootCached (core L (precision L)) {b with pc:=0} :=
    NLAFFTClientBatchedCoreStoppedZeroSetup.cache_transfer _ b {b with pc:=0} cb (fun _ _=>rfl)
  have pb0 : NLAFFTClientBatchedCoreArbitraryOrderSetup.PaddedCached L (precision L) (depth L) {b with pc:=0} :=
    NLAFFTClientBatchedCoreArbitraryOrderSetup.padded_transfer L (precision L) (depth L) b {b with pc:=0} pb (fun _ _=>rfl)
  obtain ⟨tx,c,ec,hc,cx,h15,h16,uc,mc,ic,rc⟩:=cropEntry_correct L (precision L) (depth L)
    s.memory {b with pc:=0} rfl cb0 pb0 ub mb
  obtain ⟨t,hAll,ht,mt,it,rt⟩ := execute_three paddingProgram (coreEntry K scheme) cropEntry s a b c
    tp tc tx ea ha eb hb ec hc
  refine ⟨tp+1+(tc+1+tx),t,hAll,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [clock]
    nlinarith only [cp,cc,cx]
  · rw [it]
    exact h15
  · rw [it]
    exact h16
  · intro col k hk
    rw [mt,it,h15]
    exact uc col k hk
  · intro z hz
    rw [mt]
    exact mc z hz
  · intro i his
    rw [it]
    exact (ic i his).trans ((ib i his).trans (ia i his))
  · intro i his
    rw [rt]
    exact (rc i his).trans ((rb i his).trans (ra i his))

end NLAFFTClientBatchedCoreArbitraryExecution

module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryCoreEntryWork
public import SpectralRegularisation.Implementation.BatchedCoreArbitraryCropEntryWork

@[expose] public section

/-! Complete ordinary-word arbitrary-order program. Dyadic size, padding, allocation,
accumulator zeroing, stopped loop and crop are all executed. -/
noncomputable section
namespace NLABatchedCoreArbitraryExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSelection
open NLABatchedCoreArbitraryPadding NLABatchedCoreArbitraryCoreEntry NLABatchedCoreArbitraryCropEntry
open NLABatchedCoreArbitraryOrderIdentity
variable {q R : ℕ}

def arbitraryProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram paddingProgram (sequenceProgram (coreEntry K scheme) cropEntry)

def clock (K q R : ℕ) (L : Layout) : ℕ :=
  NLABatchedCoreStoppedRoot.rootClock K q R (core L (precision L)) (depth L)+
    3*depth L+(L.alpha+L.beta)*(8*precision L+12*L.halfPrecision+41)+
      L.beta*(28*L.outputCount+8*gap L (precision L)+82)+371

theorem arbitraryProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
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
  have ca0 : NLABatchedCoreArbitraryOrderSetup.PaddedCached L (precision L) (depth L) {a with pc:=0} :=
    NLABatchedCoreArbitraryOrderSetup.padded_transfer L (precision L) (depth L) a {a with pc:=0} ca (fun _ _=>rfl)
  obtain ⟨tc,b,eb,hb,cc,cb,pb,ub,mb,ib,rb⟩:=coreEntry_correct K scheme hK hq L
    (precision L) (depth L) rfl hn hw s.memory {a with pc:=0} rfl ca0 hU ma va wa
  have cb0 : NLABatchedCoreStoppedCache.RootCached (core L (precision L)) {b with pc:=0} :=
    NLABatchedCoreStoppedZeroSetup.cache_transfer _ b {b with pc:=0} cb (fun _ _=>rfl)
  have pb0 : NLABatchedCoreArbitraryOrderSetup.PaddedCached L (precision L) (depth L) {b with pc:=0} :=
    NLABatchedCoreArbitraryOrderSetup.padded_transfer L (precision L) (depth L) b {b with pc:=0} pb (fun _ _=>rfl)
  obtain ⟨tx,c,ec,hc,cx,h15,h16,uc,mc,ic,rc⟩:=cropEntry_correct L (precision L) (depth L)
    s.memory {b with pc:=0} rfl cb0 pb0 ub mb
  let b':=relocateState (coreEntry K scheme).length c
  have hPair:=execute_sequence (coreEntry K scheme) cropEntry {a with pc:=0} b c tc tx eb hb ec
  have hb' : Halted (sequenceProgram (coreEntry K scheme) cropEntry) b' := halted_sequence _ _ c hc
  let t:=relocateState paddingProgram.length b'
  have hAll:=execute_sequence paddingProgram (sequenceProgram (coreEntry K scheme) cropEntry)
    s a b' tp (tc+1+tx) ea ha hPair
  have ht : Halted (arbitraryProgram K scheme) t := halted_sequence _ _ b' hb'
  refine ⟨tp+1+(tc+1+tx),t,hAll,ht,?_,h15,h16,?_,mc,?_,?_⟩
  · dsimp only [clock]
    nlinarith only [cp,cc,cx]
  · intro col k hk
    change NLAPolynomialDegree.readComplex c.memory (c.indices 15) (col.val*L.outputCount+k)=_
    rw [h15]
    exact uc col k hk
  · intro i his
    exact (ic i his).trans ((ib i his).trans (ia i his))
  · intro i his
    exact (rc i his).trans ((rb i his).trans (ra i his))

end NLABatchedCoreArbitraryExecution

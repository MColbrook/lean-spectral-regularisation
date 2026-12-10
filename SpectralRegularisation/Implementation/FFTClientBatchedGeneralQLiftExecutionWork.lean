module

/- Attributed source port of BatchedGeneralQLiftExecutionWork; original pinned source SHA256 564df22f8714678d636f1992c706ef4b0e3e004d95b4f8619c80cb35fa48bdb7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftPaddingEntriesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftCoreEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftCropEntriesWork

@[expose] public section

/-! Executed coefficient-order lift H=2n+2, actual stopped-core call,
physical removal of the shift, then actual coefficient reversal. Neither
rank nor RHS count is padded. The source arrays are ordinary words with
counts n, n-1 and n; no lifted arrays, core output or trace is supplied. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftSetup NLAFFTClientBatchedGeneralQLiftAlgebra NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedGeneralQLiftPaddingEntries NLAFFTClientBatchedGeneralQLiftCoreEntry NLAFFTClientBatchedGeneralQLiftCropEntries
open NLAFFTClientBatchedCoreHalfSwapCoefficient
variable {q R : ℕ}

def liftProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram leftEntry (sequenceProgram rightEntry
    (sequenceProgram (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry)))

def sourceBase (L : Layout) : ℕ:=NLAFFTClientBatchedCoreArbitraryOrderData.finalBase (coreLayout L)
  (NLAFFTClientBatchedCoreArbitraryOrderSelection.precision (coreLayout L))

def resultBase (L : Layout) : ℕ:=reverseBase L (cropBase L (sourceBase L))

def liftClock (K q R : ℕ) (L : Layout) : ℕ:=
  NLAFFTClientBatchedCoreArbitraryExecution.clock K q R (coreLayout L)+
    L.width*(8*order L.n+12*truncation L.n+41)+L.rhs*(8*order L.n+12*L.n+41)+
      L.rhs*(20*quotientCount L.n+41)+L.rhs*(11*quotientCount L.n+17)+277

theorem liftProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s)
    (hU : L.weights+2*(L.width*L.n) ≤ L.base)
    (hV : L.left+2*(L.width*(L.n-1)) ≤ L.base)
    (hW : L.right+2*(L.rhs*L.n) ≤ L.base) :
    ∃ ticks t,execute (liftProgram K scheme) ticks s=some t ∧ Halted (liftProgram K scheme) t ∧
      ticks ≤ liftClock K q R L ∧ t.indices 15=resultBase L ∧
      t.indices 16=resultBase L+2*quotientCount L.n*L.rhs ∧
      (∀ col : Fin L.rhs,∀ k<quotientCount L.n,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15) (col.val*quotientCount L.n+k)=
          (quotientModel L s.memory col).coeff k) ∧
      (∀ z,z<L.base → t.memory z=s.memory z) ∧
      (∀ i,28700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,a,ea,ha,ca,cacheA,rowsA,ma,ia,ra⟩:=leftEntry_correct L s hpc hi hV
  have cacheA0 : Cached L {a with pc:=0}:=cached_transfer L a _ cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,cacheB,rowsB,mb,ib,rb⟩:=rightEntry_correct L {a with pc:=0} rfl cacheA0 hW
  have hBaseLeft:=base_before_left L
  have hBaseRight : L.base ≤ rightBase L:=by dsimp only [rightBase,leftBase];omega
  have prefixA : ∀ z,z<L.base → a.memory z=s.memory z:=fun z hz=>ma z (Or.inl (lt_of_lt_of_le hz hBaseLeft))
  have prefixB : ∀ z,z<L.base → b.memory z=s.memory z:=by
    intro z hz
    exact (mb z (Or.inl (lt_of_lt_of_le hz hBaseRight))).trans (prefixA z hz)
  have rowsAB : Rows b.memory (leftBase L) L.width (order L.n)
      (fun row=>Polynomial.X^(gap L.n)*rowPolynomial s.memory L.left (truncation L.n) row):=
    rows_prefix_transfer a.memory b.memory (leftBase L) L.width (order L.n) (rightBase L) _ rowsA
      (left_before_right L) (fun z hz=>mb z (Or.inl hz))
  have rowsB0 : Rows b.memory (rightBase L) L.rhs (order L.n)
      (fun row=>rowPolynomial s.memory L.right L.n row) := by
    intro row hr k hk
    have h:=rowsB row hr k hk
    change NLAPolynomialDegree.readComplex b.memory (rightBase L) (row*order L.n+k)=
      (rowPolynomial a.memory L.right L.n row).coeff k at h
    rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory a.memory L.right L.rhs L.n row L.base prefixA hW hr] at h
    exact h
  have cacheB0 : Cached L {b with pc:=0}:=cached_transfer L b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,c15,c16,valuesC,mc,ic,rc⟩:=coreEntry_correct K scheme hK hq
    L s.memory {b with pc:=0} rfl cacheB0 hU prefixB rowsAB rowsB0
  have c15' : c.indices 15=sourceBase L:=c15
  have c16' : c.indices 16=sourceBase L+2*coreCount L.n*L.rhs:=by simpa only [c15'] using c16
  have valuesC' : ∀ col : Fin L.rhs,∀ k<coreCount L.n,
      NLAPolynomialDegree.readComplex c.memory (sourceBase L) (col.val*coreCount L.n+k)=
        (Polynomial.X^(gap L.n)*lowSum L s.memory col).coeff k:=by simpa only [c15'] using valuesC
  have cacheC0 : Cached L {c with pc:=0}:=cached_transfer L c _ cacheC (fun _ _=>rfl)
  obtain ⟨td,d,ed,hd,cd,cacheD,d15,d16,rowsD,md,id,rd⟩:=cropEntry_correct L s.memory (sourceBase L)
    {c with pc:=0} rfl cacheC0 c15' c16' valuesC'
  have cacheD0 : Cached L {d with pc:=0}:=cached_transfer L d _ cacheD (fun _ _=>rfl)
  obtain ⟨te,e,ee,he,ce,_cacheE,e15,e16,valuesE,me,ie,re⟩:=reverseEntry_correct L s.memory (cropBase L (sourceBase L))
    {d with pc:=0} rfl cacheD0 d15 d16 rowsD
  let tail:=relocateState cropEntry.length e
  have eTail:=execute_sequence cropEntry reverseEntry {c with pc:=0} d e td te ed hd ee
  have hTail : Halted (sequenceProgram cropEntry reverseEntry) tail:=halted_sequence _ _ e he
  let middle:=relocateState (coreEntry K scheme).length tail
  have eMiddle:=execute_sequence (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry)
    {b with pc:=0} c tail tc (td+1+te) ec hc eTail
  have hMiddle : Halted (sequenceProgram (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry)) middle:=
    halted_sequence _ _ tail hTail
  let rest:=relocateState rightEntry.length middle
  have eRest:=execute_sequence rightEntry (sequenceProgram (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry))
    {a with pc:=0} b middle tb (tc+1+(td+1+te)) eb hb eMiddle
  have hRest : Halted (sequenceProgram rightEntry
      (sequenceProgram (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry))) rest:=halted_sequence _ _ middle hMiddle
  let t:=relocateState leftEntry.length rest
  have eAll:=execute_sequence leftEntry (sequenceProgram rightEntry
    (sequenceProgram (coreEntry K scheme) (sequenceProgram cropEntry reverseEntry))) s a rest ta
      (tb+1+(tc+1+(td+1+te))) ea ha eRest
  have hAll : Halted (liftProgram K scheme) t:=halted_sequence _ _ rest hRest
  have hBaseBuffer:=base_before_buffer L
  have hBufferSource : buffer L ≤ sourceBase L:=
    NLAFFTClientBatchedCoreArbitraryOrderData.buffer_before_final (coreLayout L)
      (NLAFFTClientBatchedCoreArbitraryOrderSelection.precision (coreLayout L))
  have hBaseCrop : L.base ≤ cropBase L (sourceBase L):=by
    have h:=hBaseBuffer.trans hBufferSource
    dsimp only [cropBase]
    omega
  have hBaseResult : L.base ≤ resultBase L:=by dsimp only [resultBase,reverseBase];omega
  refine ⟨ta+1+(tb+1+(tc+1+(td+1+te))),t,eAll,hAll,?_,e15,e16,?_,?_,?_,?_⟩
  · dsimp only [liftClock]
    omega
  · intro col k hk
    simpa only [t,rest,middle,tail,relocateState,e15,resultBase] using valuesE col k hk
  · intro z hz
    exact (me z (Or.inl (lt_of_lt_of_le hz hBaseResult))).trans
      ((md z (Or.inl (lt_of_lt_of_le hz hBaseCrop))).trans
        ((mc z (lt_of_lt_of_le hz hBaseBuffer)).trans (prefixB z hz)))
  · intro i hi
    exact (ie i hi).trans ((id i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi))))
  · intro i hi
    exact (re i hi).trans ((rd i hi).trans ((rc i hi).trans ((rb i hi).trans (ra i hi))))

end NLAFFTClientBatchedGeneralQLiftExecution

module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryPaddingEntryWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryPadding
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSetup
open NLABatchedCoreArbitraryOrderSelection NLABatchedCoreArbitraryPaddingEntry
open NLABatchedCoreHalfSwapCoefficient NLAPolynomialCoefficientArrayView

theorem rows_prefix (initial memory : ℕ → ℝ) (base entries count boundary : ℕ)
    (p : ℕ → Polynomial ℂ) (hs : base+2*(entries*count) ≤ boundary)
    (hm : ∀ z,z<boundary → memory z=initial z) (hp : Rows initial base entries count p) :
    Rows memory base entries count p := by
  intro row hr k hk
  have hRow:=Nat.mul_le_mul_right count (show row+1 ≤ entries by omega)
  have hIndex : row*count+k<entries*count := by nlinarith only [hRow,hk]
  have hComplex : NLAPolynomialDegree.readComplex memory base (row*count+k)=
      NLAPolynomialDegree.readComplex initial base (row*count+k) := by
    apply Complex.ext <;> dsimp only [NLAPolynomialDegree.readComplex] <;> apply hm <;> omega
  exact hComplex.trans (hp row hr k hk)

def paddingProgram : Program := sequenceProgram preparationProgram (sequenceProgram leftEntry rightEntry)

theorem paddingProgram_correct (L : Layout) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute paddingProgram ticks s=some t ∧ Halted paddingProgram t ∧
      ticks ≤ 3*depth L+(L.alpha+L.beta)*(8*precision L+12*L.halfPrecision+41)+155 ∧
      PaddedCached L (precision L) (depth L) t ∧
      L.halfPrecision ≤ precision L ∧ L.alpha ≤ precision L ∧ 0<precision L ∧
      precision L<2*max 1 (max L.halfPrecision L.alpha) ∧
      Rows t.memory (NLABatchedCoreArbitraryOrderData.leftBase L) L.alpha (precision L)
        (fun row=>Polynomial.X^(gap L (precision L))*rowPolynomial s.memory L.left L.halfPrecision row) ∧
      Rows t.memory (NLABatchedCoreArbitraryOrderData.rightBase L (precision L)) L.beta (precision L)
        (fun row=>rowPolynomial s.memory L.right L.halfPrecision row) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,ha,ca,hn,hw,hpos,hup,ma,ra,ia⟩:=preparationProgram_correct L s hp hi
  have ca0 : PaddedCached L (precision L) (depth L) {a with pc:=0} :=
    padded_transfer L (precision L) (depth L) a {a with pc:=0} ca (fun _ _=>rfl)
  obtain ⟨tl,b,eb,hb,cl,cb,vl,ml,il,rl⟩:=leftEntry_correct L (precision L) (depth L)
    {a with pc:=0} rfl ca0 hn hV
  have cb0 : PaddedCached L (precision L) (depth L) {b with pc:=0} :=
    padded_transfer L (precision L) (depth L) b {b with pc:=0} cb (fun _ _=>rfl)
  obtain ⟨tr,c,ec,hc,cr,cc,wr,mr,ir,rr⟩:=rightEntry_correct L (precision L) (depth L)
    {b with pc:=0} rfl cb0 hn hW
  let b':=relocateState leftEntry.length c
  have hPairs:=execute_sequence leftEntry rightEntry {a with pc:=0} b c tl tr eb hb ec
  have hb' : Halted (sequenceProgram leftEntry rightEntry) b' := halted_sequence _ _ c hc
  let t:=relocateState preparationProgram.length b'
  have hAll:=execute_sequence preparationProgram (sequenceProgram leftEntry rightEntry)
    s a b' (3*depth L+39) (tl+1+tr) ea ha hPairs
  have ht : Halted paddingProgram t := halted_sequence _ _ b' hb'
  have ccT : PaddedCached L (precision L) (depth L) t :=
    padded_transfer L (precision L) (depth L) c t cc (fun _ _=>rfl)
  have hB : L.buffer ≤ NLABatchedCoreArbitraryOrderData.leftBase L := by dsimp only [NLABatchedCoreArbitraryOrderData.leftBase];omega
  have hLR : NLABatchedCoreArbitraryOrderData.leftBase L ≤ NLABatchedCoreArbitraryOrderData.rightBase L (precision L) := by dsimp only [NLABatchedCoreArbitraryOrderData.rightBase];omega
  have hPrefixB : ∀ z,z<NLABatchedCoreArbitraryOrderData.leftBase L → b.memory z=s.memory z := by
    intro z hz
    exact (ml z (Or.inl hz)).trans (congrFun ma z)
  have hRowsLeft : Rows c.memory (NLABatchedCoreArbitraryOrderData.leftBase L) L.alpha (precision L)
      (fun row=>Polynomial.X^(gap L (precision L))*rowPolynomial s.memory L.left L.halfPrecision row) := by
    apply rows_prefix b.memory c.memory (NLABatchedCoreArbitraryOrderData.leftBase L) L.alpha (precision L)
      (NLABatchedCoreArbitraryOrderData.rightBase L (precision L)) _ (by dsimp only [NLABatchedCoreArbitraryOrderData.rightBase];ring_nf;exact Nat.le_refl _)
      (fun z hz=>mr z (Or.inl hz))
    simpa only [ma] using vl
  have hRowsRight : Rows c.memory (NLABatchedCoreArbitraryOrderData.rightBase L (precision L)) L.beta (precision L)
      (fun row=>rowPolynomial s.memory L.right L.halfPrecision row) := by
    intro row hr k hk
    have h:=wr row hr k hk
    have he:=NLAPolynomialArrayViewFrame.row_prefix s.memory b.memory L.right L.beta L.halfPrecision
      row (NLABatchedCoreArbitraryOrderData.leftBase L) hPrefixB (hW.trans hB) hr
    change NLAPolynomialDegree.readComplex c.memory (NLABatchedCoreArbitraryOrderData.rightBase L (precision L))
      (row*precision L+k)=(rowPolynomial b.memory L.right L.halfPrecision row).coeff k at h
    rw [he] at h
    exact h
  have htMem : t.memory=c.memory := rfl
  have htIndices : t.indices=c.indices := rfl
  have htReals : t.registers=c.registers := rfl
  refine ⟨(3*depth L+39)+1+(tl+1+tr),t,hAll,ht,?_,ccT,hn,hw,hpos,hup,
    ?_,?_,?_,?_,?_⟩
  · nlinarith only [cl,cr]
  · rw [htMem];exact hRowsLeft
  · rw [htMem];exact hRowsRight
  · intro z hz
    rw [htMem]
    exact (mr z (Or.inl (lt_of_lt_of_le hz (hB.trans hLR)))).trans
      (hPrefixB z (lt_of_lt_of_le hz hB))
  · intro i his
    rw [htIndices]
    exact (ir i his).trans ((il i his).trans (ia i his))
  · intro i his
    rw [htReals]
    exact (rr i his).trans ((rl i his).trans (congrFun ra i))

end NLABatchedCoreArbitraryPadding

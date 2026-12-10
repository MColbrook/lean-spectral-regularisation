module

/- Attributed source port of BatchedGeneralQRemainderPaddingWork; original pinned source SHA256 ad0b5adec7fa809111aa7d6217bb4634059855513c2051c788ee6bc3f51ca002. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderEntriesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderPadding
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderAllocation NLAFFTClientBatchedGeneralQRemainderSettings
open NLAFFTClientBatchedGeneralQRemainderEntries NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView

def paddingProgram : Program:=sequenceProgram (paddingEntry .right)
  (sequenceProgram (paddingEntry .modulus) (paddingEntry .quotient))

def paddingClock (L : Layout) : ℕ:=L.rhs*(8*count L+12*L.n+41)+
  (8*count L+12*modulusCount L+41)+L.rhs*(8*count L+12*quotientCount L+41)+203

theorem relocate_memory (offset : ℕ) (s : MachineState) :
    (relocateState offset s).memory=s.memory := by rfl

theorem paddingProgram_correct (L : Layout) (qbase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : Cached L qbase s) (hqbase : L.base ≤ qbase)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base) :
    ∃ ticks t,execute paddingProgram ticks s=some t ∧ Halted paddingProgram t ∧
      ticks ≤ paddingClock L ∧ Cached L qbase t ∧
      Rows t.memory (paddedRight L qbase) L.rhs (count L)
        (fun row=>rowPolynomial s.memory L.wsource L.n row) ∧
      Rows t.memory (paddedModulus L qbase) 1 (count L)
        (fun row=>rowPolynomial s.memory L.qsource (modulusCount L) row) ∧
      Rows t.memory (paddedQuotient L qbase) L.rhs (count L)
        (fun row=>rowPolynomial s.memory qbase (quotientCount L) row) ∧
      (∀ z,z<paddedRight L qbase → t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨hW,hN⟩:=right_padding_domain L qbase hqbase hWS
  obtain ⟨hQ,hM⟩:=modulus_padding_domain L qbase hqbase hQS
  obtain ⟨hT,hC⟩:=quotient_padding_domain L qbase
  obtain ⟨ta,a,ea,ha,ca,cacheA,rowsA,ma,ia,ra⟩:=paddingEntry_correct .right L qbase s hp hc hW hN
  have cacheA0 : Cached L qbase {a with pc:=0}:=cached_transfer L qbase a _ cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,cacheB,rowsB,mb,ib,rb⟩:=paddingEntry_correct .modulus L qbase
    {a with pc:=0} rfl cacheA0
      (by simpa only [paddingSource,paddingRows,paddingCount,paddingOutput,Nat.one_mul] using hQ) hM
  have cacheB0 : Cached L qbase {b with pc:=0}:=cached_transfer L qbase b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,rowsC,mc,ic,rc⟩:=paddingEntry_correct .quotient L qbase
    {b with pc:=0} rfl cacheB0 hT hC
  obtain ⟨_hCW,hRM,hMT,_hTF,_hFS,_hSR⟩:=NLAFFTClientBatchedGeneralQRemainderFrame.table_order L qbase
  have hRT : paddedRight L qbase+2*(L.rhs*count L) ≤ paddedQuotient L qbase := by omega
  have hQT : L.qsource+2*(1*modulusCount L) ≤ paddedRight L qbase := by
    have hm:=Nat.min_le_left (L.n+1) (count L)
    dsimp only [modulusCount,paddedRight,commonBase,quotientEnd]
    omega
  have hTT : qbase+2*(L.rhs*quotientCount L) ≤ paddedRight L qbase := by
    dsimp only [paddedRight,commonBase,quotientEnd]
    omega
  have preA : ∀ z,z<paddedRight L qbase → a.memory z=s.memory z:=fun z hz=>ma z (Or.inl hz)
  have preB : ∀ z,z<paddedRight L qbase → b.memory z=s.memory z := by
    intro z hz
    exact (mb z (Or.inl (by dsimp only [paddingOutput];omega))).trans (preA z hz)
  have rowsAB : Rows b.memory (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial s.memory L.wsource L.n row) :=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer a.memory b.memory _ _ _ _ _ rowsA
      (by simpa only [paddingOutput,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hRM)
        (fun z hz=>mb z (Or.inl hz))
  have rowsAC : Rows c.memory (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial s.memory L.wsource L.n row) :=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer b.memory c.memory _ _ _ _ _ rowsAB
      (by simpa only [paddingOutput,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hRT)
        (fun z hz=>mc z (Or.inl hz))
  have rowsB0 : Rows b.memory (paddedModulus L qbase) 1 (count L)
      (fun row=>rowPolynomial s.memory L.qsource (modulusCount L) row) := by
    intro row hr k hk
    have hv:=rowsB row hr k hk
    change NLAPolynomialDegree.readComplex b.memory (paddedModulus L qbase) (row*count L+k)=
      (rowPolynomial a.memory L.qsource (modulusCount L) row).coeff k at hv
    rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory a.memory L.qsource 1 (modulusCount L) row
      (paddedRight L qbase) preA hQT hr] at hv
    exact hv
  have rowsBC : Rows c.memory (paddedModulus L qbase) 1 (count L)
      (fun row=>rowPolynomial s.memory L.qsource (modulusCount L) row) :=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer b.memory c.memory _ _ _ _ _ rowsB0
      (by simpa only [paddingOutput,Nat.one_mul] using hMT) (fun z hz=>mc z (Or.inl hz))
  have rowsC0 : Rows c.memory (paddedQuotient L qbase) L.rhs (count L)
      (fun row=>rowPolynomial s.memory qbase (quotientCount L) row) := by
    intro row hr k hk
    have hv:=rowsC row hr k hk
    change NLAPolynomialDegree.readComplex c.memory (paddedQuotient L qbase) (row*count L+k)=
      (rowPolynomial b.memory qbase (quotientCount L) row).coeff k at hv
    rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory b.memory qbase L.rhs (quotientCount L) row
      (paddedRight L qbase) preB hTT hr] at hv
    exact hv
  let tail:=relocateState (paddingEntry .modulus).length c
  have eTail:=execute_sequence (paddingEntry .modulus) (paddingEntry .quotient) {a with pc:=0} b c tb tc eb hb ec
  have hTail : Halted (sequenceProgram (paddingEntry .modulus) (paddingEntry .quotient)) tail:=halted_sequence _ _ c hc
  let t:=relocateState (paddingEntry .right).length tail
  have eAll:=execute_sequence (paddingEntry .right) (sequenceProgram (paddingEntry .modulus) (paddingEntry .quotient))
    s a tail ta (tb+1+tc) ea ha eTail
  have cacheT : Cached L qbase t:=cached_transfer L qbase c t cacheC (fun _ _=>rfl)
  have ca' : ta ≤ L.rhs*(8*count L+12*L.n+41)+67:=by simpa only [paddingRows,paddingCount] using ca
  have cb' : tb ≤ 1*(8*count L+12*modulusCount L+41)+67:=by simpa only [paddingRows,paddingCount] using cb
  have cc' : tc ≤ L.rhs*(8*count L+12*quotientCount L+41)+67:=by simpa only [paddingRows,paddingCount] using cc
  have hAll : Halted paddingProgram t:=halted_sequence _ _ tail hTail
  have hMemory : t.memory=c.memory:=by simp only [t,tail,relocate_memory]
  refine ⟨ta+1+(tb+1+tc),t,eAll,hAll,?_,cacheT,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [paddingClock]
    simp only [Nat.one_mul] at cb'
    omega
  · rw [hMemory]
    exact rowsAC
  · rw [hMemory]
    exact rowsBC
  · rw [hMemory]
    exact rowsC0
  · intro z hz
    exact (mc z (Or.inl (by dsimp only [paddingOutput];omega))).trans (preB z hz)
  · intro i hi
    exact (ic i hi).trans ((ib i hi).trans (ia i hi))
  · intro i hi
    exact (rc i hi).trans ((rb i hi).trans (ra i hi))

end NLAFFTClientBatchedGeneralQRemainderPadding

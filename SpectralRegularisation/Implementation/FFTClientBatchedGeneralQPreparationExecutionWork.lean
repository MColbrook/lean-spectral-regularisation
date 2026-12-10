module

/- Attributed source port of BatchedGeneralQPreparationExecutionWork; original pinned source SHA256 d70b6be8ee8c2b8e994973293760bceeb5f4adc166ffc4a195aa2adb341ac6c0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQReverseRowsEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQMonicEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQInversePaddingEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQProductEntryWork

@[expose] public section

/-! Ordinary monic-Q and V words execute row reversal, the whole concrete
Newton reciprocal, inverse padding and actual scalar-column multiplication.
Persistent arrays lie before each reused scratch region. No inverse,
prepared V, intermediate execution or address frontier is a raw premise. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQPreparationExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationSetup NLAFFTClientBatchedGeneralQPreparationAlgebra
open NLAFFTClientBatchedGeneralQReverseRowsEntry NLAFFTClientBatchedGeneralQMonicEntry
open NLAFFTClientBatchedGeneralQInversePaddingEntry NLAFFTClientBatchedGeneralQProductEntry
variable {q R : ℕ}

def preparationProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram reverseRowsEntry (sequenceProgram (monicEntry K)
    (sequenceProgram inversePaddingEntry (productEntry K scheme)))

def preparationClock (K q R n width base : ℕ) : ℕ:=
  width*(11*n+17)+NLAFFTClientBatchedMonicReciprocalExecution.monicClock K n+19*n+
    NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (productLayout n width base)+96

def frameEnd (K q R n width base : ℕ) : ℕ:=
  max (NLAFFTClientBatchedGeneralQPreparationData.endAddress K q R n width base)
    (max (inversePaddedBase n width base+2*n) (preparedBase n width base+2*(width*(n-1))))

theorem reverse_prefix_transfer (n width source base : ℕ) (initial before after : ℕ → ℝ)
    (hRows : NLAFFTClientBatchedRowReverseData.Reversed initial before source base width n)
    (hPrefix : ∀ z,z<monicBase n width base → after z=before z) :
    NLAFFTClientBatchedRowReverseData.Reversed initial after source base width n := by
  intro row hr k hk
  have hm:=Nat.mul_le_mul_right n (show row+1≤width by omega)
  have hEnd : base+2*(row*n+k+1) ≤ monicBase n width base := by
    dsimp only [monicBase]
    nlinarith only [hm,hk]
  exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix before after base (row*n+k)
    (monicBase n width base) hPrefix hEnd).trans (hRows row hr k hk)

theorem preparationProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (n width qsource vsource base : ℕ)
    (Q : Polynomial ℂ) (hQ : Q.Monic) (hDegree : Q.natDegree=n)
    (s : MachineState) (hpc : s.pc=0) (hn : s.indices 0=n) (hw : s.indices 1=width)
    (hQS : s.indices 15=qsource) (hVS : s.indices 16=vsource) (hBase : s.indices 17=base)
    (hSeparateQ : qsource+2*(n+1) ≤ base) (hSeparateV : vsource+2*(width*n) ≤ base)
    (hWordsQ : ∀ i<n+1,readComplex s.memory qsource i=Q.coeff i) :
    ∃ ticks t,execute (preparationProgram K scheme) ticks s=some t ∧ Halted (preparationProgram K scheme) t ∧
      ticks ≤ preparationClock K q R n width base ∧
      t.indices 15=preparedBase n width base ∧ t.indices 16=preparedBase n width base+2*(width*(n-1)) ∧
      (∀ row<width,∀ k<n-1,readComplex t.memory (preparedBase n width base) (row*(n-1)+k)=
        (preparedPolynomial n vsource Q s.memory row).coeff k) ∧
      (∀ z,z<base ∨ frameEnd K q R n width base ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28430 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,a,ea,ha,ca,cacheA,rowsA,ma,ia,ra⟩:=reverseRowsEntry_correct n width qsource vsource base s
    hpc hn hw hQS hVS hBase hSeparateV
  have cacheA0 : Cached n width qsource vsource base {a with pc:=0}:=
    cached_transfer n width qsource vsource base a _ cacheA (fun _ _=>rfl)
  have wordsA : ∀ i<n+1,readComplex a.memory qsource i=Q.coeff i := by
    intro i hi
    have hEnd : qsource+2*(i+1)≤base:=by omega
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix s.memory a.memory qsource i base
      (fun z hz=>ma z (Or.inl hz)) hEnd).trans (hWordsQ i hi)
  obtain ⟨tb,b,eb,hb,cb,cacheB,inverseB,mb,ib,rb⟩:=monicEntry_correct K hK n width qsource vsource base
    Q hQ hDegree {a with pc:=0} rfl cacheA0 hSeparateQ wordsA
  have cacheB0 : Cached n width qsource vsource base {b with pc:=0}:=
    cached_transfer n width qsource vsource base b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,inverseC,mc,ic,rc⟩:=inversePaddingEntry_correct n width qsource vsource base Q
    {b with pc:=0} rfl cacheB0 inverseB
  have rowsB : NLAFFTClientBatchedRowReverseData.Reversed s.memory b.memory vsource base width n:=
    reverse_prefix_transfer n width vsource base s.memory a.memory b.memory rowsA (fun z hz=>mb z (Or.inl hz))
  have hMonoPad : monicBase n width base ≤ inversePaddedBase n width base:=by dsimp only [inversePaddedBase];omega
  have rowsC : NLAFFTClientBatchedRowReverseData.Reversed s.memory c.memory vsource base width n:=
    reverse_prefix_transfer n width vsource base s.memory b.memory c.memory rowsB
      (fun z hz=>mc z (Or.inl (lt_of_lt_of_le hz hMonoPad)))
  have cacheC0 : Cached n width qsource vsource base {c with pc:=0}:=
    cached_transfer n width qsource vsource base c _ cacheC (fun _ _=>rfl)
  obtain ⟨td,d,ed,hd,cd,cacheD,d15,d16,ud,md,id,rd⟩:=productEntry_correct K scheme hK hq
    n width qsource vsource base Q s.memory {c with pc:=0} rfl cacheC0 rowsC inverseC
  let pair:=relocateState inversePaddingEntry.length d
  have ePair:=execute_sequence inversePaddingEntry (productEntry K scheme) {b with pc:=0} c d tc td ec hc ed
  have hPair : Halted (sequenceProgram inversePaddingEntry (productEntry K scheme)) pair:=halted_sequence _ _ d hd
  let triple:=relocateState (monicEntry K).length pair
  have eTriple:=execute_sequence (monicEntry K) (sequenceProgram inversePaddingEntry (productEntry K scheme))
    {a with pc:=0} b pair tb (tc+1+td) eb hb ePair
  have hTriple : Halted (sequenceProgram (monicEntry K) (sequenceProgram inversePaddingEntry (productEntry K scheme))) triple:=
    halted_sequence _ _ pair hPair
  let t:=relocateState reverseRowsEntry.length triple
  have he:=execute_sequence reverseRowsEntry
    (sequenceProgram (monicEntry K) (sequenceProgram inversePaddingEntry (productEntry K scheme)))
    s a triple ta (tb+1+(tc+1+td)) ea ha eTriple
  have ht : Halted (preparationProgram K scheme) t:=halted_sequence _ _ triple hTriple
  have hMonoEnd : monicBase n width base≤NLAFFTClientBatchedMonicReciprocalData.endAddress K n (monicBase n width base) := by
    dsimp only [NLAFFTClientBatchedMonicReciprocalData.endAddress,NLAFFTClientBatchedMonicReciprocalData.workBase,
      NLAFFTClientBatchedMonicReciprocalData.reversedBase]
    omega
  have hBaseMono:=base_before_monic n width base
  have hBasePrepared : base≤preparedBase n width base:=by
    rw [prepared_base_eq]
    omega
  have hBaseArena:=base_before_arena n width base
  have hMonoCap : NLAFFTClientBatchedMonicReciprocalData.endAddress K n (monicBase n width base)≤frameEnd K q R n width base:=
    (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have hGridCap : NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R
      (NLAFFTClientBatchedScalarColumnProductData.gridLayout (productLayout n width base))≤frameEnd K q R n width base:=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have hPadCap : inversePaddedBase n width base+2*n≤frameEnd K q R n width base:=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hOutCap : preparedBase n width base+2*(width*(n-1))≤frameEnd K q R n width base:=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  refine ⟨ta+1+(tb+1+(tc+1+td)),t,he,ht,?_,d15,d16,?_,?_,?_,?_⟩
  · dsimp only [preparationClock]
    omega
  · simpa only [t,triple,pair,relocateState] using ud
  · intro z hz
    have hzM : z<monicBase n width base ∨ NLAFFTClientBatchedMonicReciprocalData.endAddress K n (monicBase n width base)≤z:=by
      rcases hz with h|h
      · exact Or.inl (lt_of_lt_of_le h hBaseMono)
      · exact Or.inr (hMonoCap.trans h)
    have hzA : z<base ∨ monicBase n width base≤z:=by
      rcases hz with h|h
      · exact Or.inl h
      · exact Or.inr (hMonoEnd.trans (hMonoCap.trans h))
    have hzP : z < inversePaddedBase n width base ∨ inversePaddedBase n width base+2*n≤z:=by
      rcases hz with h|h
      · exact Or.inl (lt_of_lt_of_le h (hBaseMono.trans hMonoPad))
      · exact Or.inr (hPadCap.trans h)
    have hzO : z<preparedBase n width base ∨ preparedBase n width base+2*(width*(n-1))≤z:=by
      rcases hz with h|h
      · exact Or.inl (lt_of_lt_of_le h hBasePrepared)
      · exact Or.inr (hOutCap.trans h)
    have hzG : z<matrixArena n width base ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R
        (NLAFFTClientBatchedScalarColumnProductData.gridLayout (productLayout n width base))≤z:=by
      rcases hz with h|h
      · exact Or.inl (lt_of_lt_of_le h hBaseArena)
      · exact Or.inr (hGridCap.trans h)
    exact (md z hzO hzG).trans ((mc z hzP).trans ((mb z hzM).trans (ma z hzA)))
  · intro i hi
    exact (id i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi)))
  · intro i hi
    exact (rd i hi).trans ((rc i hi).trans ((rb i hi).trans (ra i hi)))

end NLAFFTClientBatchedGeneralQPreparationExecution

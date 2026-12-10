module

/- Attributed source port of BatchedGeneralQQuotientExecutionWork; original pinned source SHA256 67cfff88b542c7b90cefeb92f519ed0e65b5528195416cb839e0bc4a04f3900c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientReverseEntriesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientPreparationEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientLiftEntryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSourceWork

@[expose] public section

/-! Ordinary monic Q and ordinary U/V/W arrays execute every reversal,
concrete reciprocal preparation, shifted stopped-core call and output crop.
No prepared polynomial, inverse, product or child trace is a raw premise. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
open NLAFFTClientBatchedGeneralQQuotientReverseEntries NLAFFTClientBatchedGeneralQQuotientPreparationEntry
open NLAFFTClientBatchedGeneralQQuotientLiftEntry NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
open scoped BigOperators
variable {q R : ℕ}

def quotientProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram leftEntry (sequenceProgram rightEntry
    (sequenceProgram (preparationEntry K scheme) (liftEntry K scheme)))

def quotientClock (K q R : ℕ) (L : Layout) : ℕ:=
  L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+
    NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock K q R L.n L.width (preparationBase L)+
      NLAFFTClientBatchedGeneralQLiftExecution.liftClock K q R (liftLayout L)+88

def resultPolynomial (L : Layout) (Q : Polynomial ℂ) (initial : ℕ → ℝ) (col : Fin L.rhs) : Polynomial ℂ:=
  ∑ a : Fin L.width,rowPolynomial initial L.usource L.n a.val*
    ((rowPolynomial initial L.vsource L.n a.val*rowPolynomial initial L.wsource L.n col.val)/ₘQ)

private theorem execute_four (P Q T U : Program) (s a b c d : MachineState) (ta tb tc td : ℕ)
    (ea : execute P ta s=some a) (ha : Halted P a)
    (eb : execute Q tb {a with pc:=0}=some b) (hb : Halted Q b)
    (ec : execute T tc {b with pc:=0}=some c) (hc : Halted T c)
    (ed : execute U td {c with pc:=0}=some d) (hd : Halted U d) :
    ∃ t,execute (sequenceProgram P (sequenceProgram Q (sequenceProgram T U)))
      (ta+1+(tb+1+(tc+1+td))) s=some t ∧
      Halted (sequenceProgram P (sequenceProgram Q (sequenceProgram T U))) t ∧
      t.memory=d.memory ∧ t.indices=d.indices ∧ t.registers=d.registers := by
  let last:=relocateState T.length d
  have el:=execute_sequence T U {b with pc:=0} c d tc td ec hc ed
  have hl : Halted (sequenceProgram T U) last:=halted_sequence _ _ d hd
  let rest:=relocateState Q.length last
  have er:=execute_sequence Q (sequenceProgram T U) {a with pc:=0} b last tb (tc+1+td) eb hb el
  have hr : Halted (sequenceProgram Q (sequenceProgram T U)) rest:=halted_sequence _ _ last hl
  let t:=relocateState P.length rest
  have et:=execute_sequence P (sequenceProgram Q (sequenceProgram T U)) s a rest ta (tb+1+(tc+1+td)) ea ha er
  have ht : Halted (sequenceProgram P (sequenceProgram Q (sequenceProgram T U))) t:=halted_sequence _ _ rest hr
  exact ⟨t,et,ht,rfl,rfl,rfl⟩

theorem quotientProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hUS : L.usource+2*(L.width*L.n) ≤ L.base)
    (hVS : L.vsource+2*(L.width*L.n) ≤ L.base) (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base)
    (hWords : ∀ i<L.n+1,NLAPolynomialDegree.readComplex s.memory L.qsource i=Q.coeff i) :
    ∃ ticks t,execute (quotientProgram K scheme) ticks s=some t ∧ Halted (quotientProgram K scheme) t ∧
      ticks ≤ quotientClock K q R L ∧
      t.indices 15=NLAFFTClientBatchedGeneralQLiftExecution.resultBase (liftLayout L) ∧
      t.indices 16=t.indices 15+2*NLABatchedGeneralQOrderLift.quotientCount L.n*L.rhs ∧
      (∀ col : Fin L.rhs,∀ k<NLABatchedGeneralQOrderLift.quotientCount L.n,
        NLAPolynomialDegree.readComplex t.memory (t.indices 15)
          (col.val*NLABatchedGeneralQOrderLift.quotientCount L.n+k)=
            (resultPolynomial L Q s.memory col).coeff k) ∧
      (∀ z,z<L.base → t.memory z=s.memory z) ∧
      (∀ i,29000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,a,ea,ha,ca,cacheA,rowsA,ma,ia,ra⟩:=leftEntry_correct L s hp hi hUS
  have cacheA0 : Cached L {a with pc:=0}:=cached_transfer L a _ cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,cacheB,rowsB,mb,ib,rb⟩:=rightEntry_correct L {a with pc:=0} rfl cacheA0 hWS
  have prefixA : ∀ z,z<L.base → a.memory z=s.memory z:=fun z hz=>ma z (Or.inl hz)
  have prefixB : ∀ z,z<L.base → b.memory z=s.memory z:=by
    intro z hz
    exact (mb z (Or.inl (lt_of_lt_of_le hz (base_before_right L)))).trans (prefixA z hz)
  have qWordsB : ∀ i<L.n+1,NLAPolynomialDegree.readComplex b.memory L.qsource i=Q.coeff i := by
    intro i hi
    have hEnd : L.qsource+2*(i+1) ≤ L.base:=by omega
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix s.memory b.memory L.qsource i L.base prefixB hEnd).trans
      (hWords i hi)
  have cacheB0 : Cached L {b with pc:=0}:=cached_transfer L b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,c15,c16,prepared,mc,ic,rc⟩:=preparationEntry_correct K scheme hK hq
    L Q hQ hDegree {b with pc:=0} rfl cacheB0 hQS hVS qWordsB
  have cacheC0 : Cached L {c with pc:=0}:=cached_transfer L c _ cacheC (fun _ _=>rfl)
  obtain ⟨td,d,ed,hd,cd,_cacheD,d15,d16,valuesD,md,id,rd⟩:=liftEntry_correct K scheme hK hq
    L {c with pc:=0} rfl cacheC0 c15 c16
  have rowsAB : Rows b.memory L.base L.width L.n
      (fun row=>(rowPolynomial s.memory L.usource L.n row).reflect (L.n-1)):=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer a.memory b.memory L.base L.width L.n (reversedRight L)
      _ rowsA (by rfl) (fun z hz=>mb z (Or.inl hz))
  have rowsAC : Rows c.memory L.base L.width L.n
      (fun row=>(rowPolynomial s.memory L.usource L.n row).reflect (L.n-1)):=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer b.memory c.memory L.base L.width L.n (preparationBase L)
      _ rowsAB (by change reversedRight L ≤ preparationBase L;exact right_before_preparation L)
        (fun z hz=>mc z (Or.inl hz))
  have rowsB0 : Rows b.memory (reversedRight L) L.rhs L.n
      (fun row=>(rowPolynomial s.memory L.wsource L.n row).reflect (L.n-1)) := by
    intro row hr k hk
    have h:=rowsB row hr k hk
    change NLAPolynomialDegree.readComplex b.memory (reversedRight L) (row*L.n+k)=
      ((rowPolynomial a.memory L.wsource L.n row).reflect (L.n-1)).coeff k at h
    rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory a.memory L.wsource L.rhs L.n row L.base prefixA hWS hr] at h
    exact h
  have rowsBC : Rows c.memory (reversedRight L) L.rhs L.n
      (fun row=>(rowPolynomial s.memory L.wsource L.n row).reflect (L.n-1)):=
    NLAFFTClientBatchedGeneralQLiftAlgebra.rows_prefix_transfer b.memory c.memory (reversedRight L) L.rhs L.n (preparationBase L)
      _ rowsB0 (by rfl) (fun z hz=>mc z (Or.inl hz))
  have sourceC (col : Fin L.rhs) (hn : 2≤L.n) :
      NLAFFTClientBatchedGeneralQLiftAlgebra.quotientModel (liftLayout L) c.memory col=resultPolynomial L Q s.memory col := by
    apply NLAFFTClientBatchedGeneralQQuotientSource.quotient_source L Q
      (fun a=>rowPolynomial s.memory L.usource L.n a.val)
      (fun a=>rowPolynomial s.memory L.vsource L.n a.val)
      (fun j=>rowPolynomial s.memory L.wsource L.n j.val) hn hQ hDegree
      (fun _=>row_degree _ _ _ _) (fun _=>row_degree _ _ _ _) (fun _=>row_degree _ _ _ _) c.memory
    · intro a k hk
      exact rowsAC a.val a.isLt k hk
    · intro a k hk
      have h:=prepared a.val a.isLt k hk
      change NLAPolynomialDegree.readComplex c.memory (c.indices 15) (a.val*(L.n-1)+k)=
        (NLAFFTClientBatchedGeneralQPreparationAlgebra.preparedPolynomial L.n L.vsource Q b.memory a.val).coeff k at h
      rw [c15] at h
      dsimp only [NLAFFTClientBatchedGeneralQPreparationAlgebra.preparedPolynomial] at h
      rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory b.memory L.vsource L.width L.n a.val L.base prefixB hVS a.isLt] at h
      exact h
    · intro j k hk
      exact rowsBC j.val j.isLt k hk
  obtain ⟨t,eAll,hAll,mt,it,rt⟩ := execute_four leftEntry rightEntry (preparationEntry K scheme)
    (liftEntry K scheme) s a b c d ta tb tc td ea ha eb hb ec hc ed hd
  refine ⟨ta+1+(tb+1+(tc+1+td)),t,eAll,hAll,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [quotientClock]
    omega
  · rw [it]
    exact d15
  · rw [it]
    exact d16
  · intro col k hk
    rw [mt,it]
    have hn : 2≤L.n:=by dsimp only [NLABatchedGeneralQOrderLift.quotientCount] at hk;omega
    have hv:=valuesD col k hk
    change NLAPolynomialDegree.readComplex d.memory (d.indices 15)
      (col.val*NLABatchedGeneralQOrderLift.quotientCount L.n+k)=
        (NLAFFTClientBatchedGeneralQLiftAlgebra.quotientModel (liftLayout L) c.memory col).coeff k at hv
    rw [sourceC col hn] at hv
    exact hv
  · intro z hz
    rw [mt]
    exact (md z (lt_of_lt_of_le hz (base_before_lift L))).trans
      ((mc z (Or.inl (lt_of_lt_of_le hz (base_before_preparation L)))).trans (prefixB z hz))
  · intro i hi
    rw [it]
    exact (id i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi)))
  · intro i hi
    rw [rt]
    exact (rd i hi).trans ((rc i hi).trans ((rb i hi).trans (ra i hi)))

end NLAFFTClientBatchedGeneralQQuotientExecution

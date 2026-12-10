module

/- Attributed source port of BatchedGeneralQRemainderProductsWork; original pinned source SHA256 7e8cb6f9d68ebb358062cf52303f2a9bf84badf7b243b84deeded423d7f65be8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderEntriesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderProductSourceWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

/-! Three executed one-side polynomial products and executed subtraction.
The ordinary padding postconditions below are internal composition facts;
the raw-input wrapper derives them by executing all three paddings. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderProducts
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderAllocation NLAFFTClientBatchedGeneralQRemainderSettings
open NLAFFTClientBatchedGeneralQRemainderEntries NLAFFTClientBatchedGeneralQRemainderProductSource
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

def productsProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (productEntry .common K scheme) (sequenceProgram (productEntry .first K scheme)
    (sequenceProgram (productEntry .second K scheme) subtractionEntry))

def productsClock (K q R : ℕ) (L : Layout) (qbase : ℕ) : ℕ :=
  NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (commonLayout L qbase)+
    NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (firstLayout L qbase)+
    NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (secondLayout L qbase)+18*(L.rhs*count L)+42

theorem productsProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (qbase : ℕ) (Q : Polynomial ℂ)
    (initial : ℕ → ℝ) (s : MachineState) (hp : s.pc=0) (hc : Cached L qbase s)
    (hqbase : L.base ≤ qbase)
    (hUS : L.usource+2*(L.width*L.n) ≤ L.base) (hVS : L.vsource+2*(L.width*L.n) ≤ L.base)
    (hPrefix : ∀ z,z<L.base → s.memory z=initial z)
    (hW : Rows s.memory (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial initial L.wsource L.n row))
    (hQ : Rows s.memory (paddedModulus L qbase) 1 (count L) (fun _=>Q))
    (hT : Rows s.memory (paddedQuotient L qbase) L.rhs (count L) (quotientPolynomial L Q initial)) :
    ∃ ticks t,execute (productsProgram K scheme) ticks s=some t ∧ Halted (productsProgram K scheme) t ∧
      ticks ≤ productsClock K q R L qbase ∧ Cached L qbase t ∧
      (∀ row : Fin L.rhs,∀ k<count L,
        NLAPolynomialDegree.readComplex t.memory (resultBase L qbase) (row.val*count L+k)=
          (remainderPolynomial L Q initial row).coeff k) ∧
      (∀ z,z<L.base → t.memory z=initial z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨hRM,hWQ,hMT,hTF,hFS,hSR⟩:=NLAFFTClientBatchedGeneralQRemainderFrame.table_order L qbase
  have hEnd:=persistent_before_arena L qbase
  have hBase : L.base ≤ commonBase L qbase := by
    dsimp only [commonBase,quotientEnd]
    omega
  have hFirst : commonBase L qbase+2*count L ≤ firstBase L qbase := by omega
  have hBA : L.base ≤ arena L qbase := by omega
  obtain ⟨ta,a,ea,ha,ca,cacheA,wordsA,ma,ia,ra⟩:=productEntry_correct .common K scheme hK hq L qbase
    s hp hc (common_domain L qbase hqbase hUS hVS)
  have wpA : Rows a.memory (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial initial L.wsource L.n row) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (commonLayout L qbase) _ _ _ _ _ _ hW
      (by dsimp only [commonLayout];omega)
      (Or.inr (by simpa only [commonLayout,Nat.one_mul] using hRM)) _ ma
  have qpA : Rows a.memory (paddedModulus L qbase) 1 (count L) (fun _=>Q) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (commonLayout L qbase) _ _ _ _ _ _ hQ
      (by dsimp only [commonLayout];simp only [Nat.one_mul];omega)
      (Or.inr (by dsimp only [commonLayout];simp only [Nat.one_mul];omega)) _ ma
  have tpA : Rows a.memory (paddedQuotient L qbase) L.rhs (count L) (quotientPolynomial L Q initial) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (commonLayout L qbase) _ _ _ _ _ _ hT
      (by dsimp only [commonLayout];omega)
      (Or.inr (by dsimp only [commonLayout];simp only [Nat.one_mul];omega)) _ ma
  have gpA : Rows a.memory (commonBase L qbase) 1 (count L) (fun _=>commonPolynomial L initial) := by
    intro row hr k hk
    have he : row=0:=by omega
    subst row
    have hv:=wordsA 0 (by change 0<(1:ℕ);decide) k hk
    simp only [productLayout,commonLayout,Nat.zero_mul,Nat.zero_add] at hv
    rw [show NLAFFTClientBatchedScalarColumnProductData.productPolynomial
      {rows:=1,inner:=L.width,count:=L.n,keep:=count L,left:=L.usource,right:=L.vsource,
        output:=commonBase L qbase,arena:=arena L qbase} s.memory 0=commonPolynomial L initial from
      common_source L qbase initial s.memory hPrefix hUS hVS] at hv
    simpa only [Nat.zero_mul,Nat.zero_add] using hv
  have cacheA0 : Cached L qbase {a with pc:=0}:=cached_transfer L qbase a _ cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,cacheB,wordsB,mb,ib,rb⟩:=productEntry_correct .first K scheme hK hq L qbase
    {a with pc:=0} rfl cacheA0 (first_domain L qbase)
  have qpB : Rows b.memory (paddedModulus L qbase) 1 (count L) (fun _=>Q) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (firstLayout L qbase) _ _ _ _ _ _ qpA
      (by dsimp only [firstLayout];simp only [Nat.one_mul];omega)
      (Or.inl (by dsimp only [firstLayout];simp only [Nat.one_mul];omega)) _ mb
  have tpB : Rows b.memory (paddedQuotient L qbase) L.rhs (count L) (quotientPolynomial L Q initial) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (firstLayout L qbase) _ _ _ _ _ _ tpA
      (by dsimp only [firstLayout];omega) (Or.inl (by dsimp only [firstLayout];omega)) _ mb
  have apB : Rows b.memory (firstBase L qbase) L.rhs (count L)
      (fun row=>NLANewtonReciprocal.truncate (count L) (rowPolynomial initial L.wsource L.n row)*
        NLANewtonReciprocal.truncate (count L) (commonPolynomial L initial)) := by
    intro row hr k hk
    have hv:=wordsB row hr k hk
    change NLAPolynomialDegree.readComplex b.memory (firstBase L qbase) (row*count L+k)=
      (NLAFFTClientBatchedScalarColumnProductData.productPolynomial (firstLayout L qbase) a.memory row).coeff k at hv
    rw [first_source L qbase initial a.memory wpA gpA ⟨row,hr⟩] at hv
    exact hv
  have cacheB0 : Cached L qbase {b with pc:=0}:=cached_transfer L qbase b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,wordsC,mc,ic,rc⟩:=productEntry_correct .second K scheme hK hq L qbase
    {b with pc:=0} rfl cacheB0 (second_domain L qbase)
  have apC : Rows c.memory (firstBase L qbase) L.rhs (count L)
      (fun row=>NLANewtonReciprocal.truncate (count L) (rowPolynomial initial L.wsource L.n row)*
        NLANewtonReciprocal.truncate (count L) (commonPolynomial L initial)) :=
    NLAFFTClientBatchedGeneralQRemainderFrame.product_preserves_rows (secondLayout L qbase) _ _ _ _ _ _ apB
      (by dsimp only [secondLayout];omega) (Or.inl hFS.le) _ mc
  have bpC : Rows c.memory (secondBase L qbase) L.rhs (count L)
      (fun row=>NLANewtonReciprocal.truncate (count L) (quotientPolynomial L Q initial row)*
        NLANewtonReciprocal.truncate (count L) Q) := by
    intro row hr k hk
    have hv:=wordsC row hr k hk
    change NLAPolynomialDegree.readComplex c.memory (secondBase L qbase) (row*count L+k)=
      (NLAFFTClientBatchedScalarColumnProductData.productPolynomial (secondLayout L qbase) b.memory row).coeff k at hv
    rw [second_source L qbase Q initial b.memory tpB qpB ⟨row,hr⟩] at hv
    exact hv
  have cacheC0 : Cached L qbase {c with pc:=0}:=cached_transfer L qbase c _ cacheC (fun _ _=>rfl)
  obtain ⟨td,d,ed,hd,cd,cacheD,wordsD,md,id,rd⟩:=subtractionEntry_correct L qbase {c with pc:=0} rfl cacheC0
  let last:=relocateState (productEntry .second K scheme).length d
  have eLast:=execute_sequence (productEntry .second K scheme) subtractionEntry {b with pc:=0} c d tc td ec hc ed
  have hLast : Halted (sequenceProgram (productEntry .second K scheme) subtractionEntry) last:=halted_sequence _ _ d hd
  let tail:=relocateState (productEntry .first K scheme).length last
  have eTail:=execute_sequence (productEntry .first K scheme)
    (sequenceProgram (productEntry .second K scheme) subtractionEntry) {a with pc:=0} b last tb (tc+1+td) eb hb eLast
  have hTail : Halted (sequenceProgram (productEntry .first K scheme)
      (sequenceProgram (productEntry .second K scheme) subtractionEntry)) tail:=halted_sequence _ _ last hLast
  let t:=relocateState (productEntry .common K scheme).length tail
  have eAll:=execute_sequence (productEntry .common K scheme) (sequenceProgram (productEntry .first K scheme)
    (sequenceProgram (productEntry .second K scheme) subtractionEntry)) s a tail ta (tb+1+(tc+1+td)) ea ha eTail
  refine ⟨ta+1+(tb+1+(tc+1+td)),t,eAll,halted_sequence _ _ tail hTail,?_,
    cached_transfer L qbase d t cacheD (fun _ _=>rfl),?_,?_,?_,?_⟩
  · dsimp only [productsClock,productLayout] at *
    omega
  · intro row k hk
    have hMul:=Nat.mul_le_mul_right (count L) (show row.val+1 ≤ L.rhs by omega)
    have hi : row.val*count L+k<L.rhs*count L:=by nlinarith only [hMul,hk]
    have hv:=wordsD (row.val*count L+k) hi
    rw [apC row.val row.isLt k hk,bpC row.val row.isLt k hk] at hv
    exact hv.trans (coefficient_identity L Q initial row k hk)
  · intro z hz
    have hzC : z<commonBase L qbase:=lt_of_lt_of_le hz hBase
    have hzF : z<firstBase L qbase:=by omega
    have hzS : z<secondBase L qbase:=by omega
    have hzO : z<resultBase L qbase:=by omega
    exact (md z (Or.inl hzO)).trans
      ((mc z (Or.inl hzS) (Or.inl (by change z<arena L qbase;omega))).trans
        ((mb z (Or.inl hzF) (Or.inl (by change z<arena L qbase;omega))).trans
          ((ma z (Or.inl hzC) (Or.inl (by change z<arena L qbase;omega))).trans (hPrefix z hz))))
  · intro i hi
    exact (id i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi)))
  · intro i hi
    exact (rd i hi).trans ((rc i hi).trans ((rb i hi).trans (ra i hi)))

end NLAFFTClientBatchedGeneralQRemainderProducts

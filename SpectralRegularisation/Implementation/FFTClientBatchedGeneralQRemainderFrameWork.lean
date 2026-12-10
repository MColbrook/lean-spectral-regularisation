module

/- Attributed source port of BatchedGeneralQRemainderFrameWork; original pinned source SHA256 857122a2c0d650feacff2b39d477e29e677eb0be57da46cb4674e0450c2ab03b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderFrame
open NLAFFTClientBatchedCoreHalfSwapCoefficient

theorem word_span (base rows count row k : ℕ) (hr : row<rows) (hk : k<count) :
    base ≤ base+2*(row*count+k) ∧ base+2*(row*count+k)+1<base+2*(rows*count) := by
  have h:=Nat.mul_le_mul_right count (show row+1≤rows by omega)
  constructor
  · omega
  · nlinarith only [h,hk]

theorem rows_transfer (before after : ℕ → ℝ) (base rows count : ℕ) (p : ℕ → Polynomial ℂ)
    (hRows : Rows before base rows count p)
    (hMemory : ∀ z,base≤z → z<base+2*(rows*count) → after z=before z) :
    Rows after base rows count p := by
  intro row hr k hk
  obtain ⟨h0,h1⟩:=word_span base rows count row k hr hk
  have re:=hMemory (base+2*(row*count+k)) h0 (by omega)
  have im:=hMemory (base+2*(row*count+k)+1) (by omega) h1
  have he : NLAPolynomialDegree.readComplex after base (row*count+k)=
      NLAPolynomialDegree.readComplex before base (row*count+k) := by
    change (⟨after (base+2*(row*count+k)),after (base+2*(row*count+k)+1)⟩:ℂ)=_
    rw [re,im]
    rfl
  exact he.trans (hRows row hr k hk)

theorem product_preserves_rows (P : NLAFFTClientBatchedScalarColumnProductData.Layout)
    (before after : ℕ → ℝ) (base rows count : ℕ) (p : ℕ → Polynomial ℂ)
    (hRows : Rows before base rows count p) (hSpan : base+2*(rows*count) ≤ P.arena)
    (hSeparate : base+2*(rows*count) ≤ P.output ∨ P.output+2*(P.rows*P.keep) ≤ base)
    (scratchEnd : ℕ)
    (hFrame : ∀ z,(z<P.output ∨ P.output+2*(P.rows*P.keep) ≤ z) →
      (z<P.arena ∨ scratchEnd≤z) → after z=before z) :
    Rows after base rows count p := by
  apply rows_transfer before after base rows count p hRows
  intro z hz0 hz1
  apply hFrame z
  · rcases hSeparate with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem table_order (L : NLAFFTClientBatchedGeneralQQuotientData.Layout) (qbase : ℕ) :
    NLAFFTClientBatchedGeneralQRemainderData.commonBase L qbase+2*NLAFFTClientBatchedGeneralQRemainderData.count L ≤
      NLAFFTClientBatchedGeneralQRemainderData.paddedRight L qbase ∧
    NLAFFTClientBatchedGeneralQRemainderData.paddedRight L qbase+2*(L.rhs*NLAFFTClientBatchedGeneralQRemainderData.count L) ≤
      NLAFFTClientBatchedGeneralQRemainderData.paddedModulus L qbase ∧
    NLAFFTClientBatchedGeneralQRemainderData.paddedModulus L qbase+2*NLAFFTClientBatchedGeneralQRemainderData.count L ≤
      NLAFFTClientBatchedGeneralQRemainderData.paddedQuotient L qbase ∧
    NLAFFTClientBatchedGeneralQRemainderData.paddedQuotient L qbase+2*(L.rhs*NLAFFTClientBatchedGeneralQRemainderData.count L)=
      NLAFFTClientBatchedGeneralQRemainderData.firstBase L qbase ∧
    NLAFFTClientBatchedGeneralQRemainderData.firstBase L qbase+2*(L.rhs*NLAFFTClientBatchedGeneralQRemainderData.count L)=
      NLAFFTClientBatchedGeneralQRemainderData.secondBase L qbase ∧
    NLAFFTClientBatchedGeneralQRemainderData.secondBase L qbase+2*(L.rhs*NLAFFTClientBatchedGeneralQRemainderData.count L)=
      NLAFFTClientBatchedGeneralQRemainderData.resultBase L qbase := by
  dsimp only [NLAFFTClientBatchedGeneralQRemainderData.paddedRight,NLAFFTClientBatchedGeneralQRemainderData.paddedModulus,
    NLAFFTClientBatchedGeneralQRemainderData.paddedQuotient,NLAFFTClientBatchedGeneralQRemainderData.firstBase,
    NLAFFTClientBatchedGeneralQRemainderData.secondBase,NLAFFTClientBatchedGeneralQRemainderData.resultBase]
  omega

end NLAFFTClientBatchedGeneralQRemainderFrame

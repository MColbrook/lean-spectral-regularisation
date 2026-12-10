module

public import SpectralRegularisation.Implementation.BatchedGeneralQRemainderDataWork

@[expose] public section

noncomputable section
namespace NLABatchedGeneralQRemainderFrame
open NLABatchedCoreHalfSwapCoefficient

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

theorem product_preserves_rows (P : NLABatchedScalarColumnProductData.Layout)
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

theorem table_order (L : NLABatchedGeneralQQuotientData.Layout) (qbase : ℕ) :
    NLABatchedGeneralQRemainderData.commonBase L qbase+2*NLABatchedGeneralQRemainderData.count L ≤
      NLABatchedGeneralQRemainderData.paddedRight L qbase ∧
    NLABatchedGeneralQRemainderData.paddedRight L qbase+2*(L.rhs*NLABatchedGeneralQRemainderData.count L) ≤
      NLABatchedGeneralQRemainderData.paddedModulus L qbase ∧
    NLABatchedGeneralQRemainderData.paddedModulus L qbase+2*NLABatchedGeneralQRemainderData.count L ≤
      NLABatchedGeneralQRemainderData.paddedQuotient L qbase ∧
    NLABatchedGeneralQRemainderData.paddedQuotient L qbase+2*(L.rhs*NLABatchedGeneralQRemainderData.count L)=
      NLABatchedGeneralQRemainderData.firstBase L qbase ∧
    NLABatchedGeneralQRemainderData.firstBase L qbase+2*(L.rhs*NLABatchedGeneralQRemainderData.count L)=
      NLABatchedGeneralQRemainderData.secondBase L qbase ∧
    NLABatchedGeneralQRemainderData.secondBase L qbase+2*(L.rhs*NLABatchedGeneralQRemainderData.count L)=
      NLABatchedGeneralQRemainderData.resultBase L qbase := by
  dsimp only [NLABatchedGeneralQRemainderData.paddedRight,NLABatchedGeneralQRemainderData.paddedModulus,
    NLABatchedGeneralQRemainderData.paddedQuotient,NLABatchedGeneralQRemainderData.firstBase,
    NLABatchedGeneralQRemainderData.secondBase,NLABatchedGeneralQRemainderData.resultBase]
  omega

end NLABatchedGeneralQRemainderFrame

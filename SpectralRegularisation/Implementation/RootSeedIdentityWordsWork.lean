module

public import SpectralRegularisation.Implementation.RootSeedIdentitySetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedIdentityMachine
open DeterministicSpectralRegularisation

theorem flat_index_injective (N row col i j : ℕ) (hc : col < N) (hj : j < N)
    (he : row*N+col=i*N+j) : row=i ∧ col=j :=by
  have hrow : row=i :=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have h1 : row*N+col < (row+1)*N :=by
        calc
          _ < row*N+N :=Nat.add_lt_add_left hc _
          _=(row+1)*N :=by ring
      have h2 : (row+1)*N ≤ i*N :=Nat.mul_le_mul_right N (by omega)
      omega
    · have h1 : i*N+j < (i+1)*N :=by
        calc
          _ < i*N+N :=Nat.add_lt_add_left hj _
          _=(i+1)*N :=by ring
      have h2 : (i+1)*N ≤ row*N :=Nat.mul_le_mul_right N (by omega)
      omega
  exact ⟨hrow,by simpa only [hrow,Nat.add_left_cancel_iff] using he⟩

theorem diagonalAddress_eq (base N i : ℕ) :
    NLAIdentityPaddingDiagonal.diagonalAddress base N i=base+2*(i*N+i) :=by
  unfold NLAIdentityPaddingDiagonal.diagonalAddress
  ring

theorem imaginary_not_diagonal (base N j i : ℕ) :
    base+2*j+1 ≠ NLAIdentityPaddingDiagonal.diagonalAddress base N i :=by
  rw [diagonalAddress_eq]
  omega

theorem off_diagonal_not_diagonal (base N row col i : ℕ) (hrc : row ≠ col)
    (hc : col < N) (hi : i < N) :
    base+2*(row*N+col) ≠ NLAIdentityPaddingDiagonal.diagonalAddress base N i :=by
  rw [diagonalAddress_eq]
  intro he
  have hFlat : row*N+col=i*N+i :=by omega
  obtain ⟨hrow,hcol⟩:=flat_index_injective N row col i i hc hi hFlat
  exact hrc (hrow.trans hcol.symm)

theorem diagonal_identity (N base : ℕ) (zero final : ℕ → ℝ)
    (hZero : ∀j < N*N, NLAPolynomialDegree.readComplex zero base j=0)
    (hOne : ∀i, i < N → final (NLAIdentityPaddingDiagonal.diagonalAddress base N i)=1)
    (hOther : ∀addr, (∀i, i < N → addr ≠ NLAIdentityPaddingDiagonal.diagonalAddress base N i) → final addr=zero addr) :
    NLARootSeedKrylovWordBridge.matrixWords N base final=1 :=by
  apply Matrix.ext
  intro row col
  have hFlat:=NLARootSeedKrylovMachine.flat_index_lt N row.val col.val row.isLt col.isLt
  have hZ:=hZero (row.val*N+col.val) hFlat
  have hZi:=congrArg Complex.im hZ
  have hZr:=congrArg Complex.re hZ
  have hZi0 : zero (base+2*(row.val*N+col.val)+1)=0 :=by
    simpa only [NLAPolynomialDegree.readComplex,Complex.zero_im] using hZi
  have hZr0 : zero (base+2*(row.val*N+col.val))=0 :=by
    simpa only [NLAPolynomialDegree.readComplex,Complex.zero_re] using hZr
  change NLAPolynomialDegree.readComplex final base (row.val*N+col.val)=(1:CMatrix N) row col
  by_cases heq : row=col
  · subst col
    have hD:=hOne row.val row.isLt
    rw [diagonalAddress_eq] at hD
    have hI:=hOther (base+2*(row.val*N+row.val)+1)
      (fun i _ => imaginary_not_diagonal base N (row.val*N+row.val) i)
    simp only [Matrix.one_apply,if_pos rfl]
    apply Complex.ext
    · change final (base+2*(row.val*N+row.val))=1
      exact hD
    · change final (base+2*(row.val*N+row.val)+1)=0
      exact hI.trans hZi0
  · have hVal : row.val ≠ col.val :=by intro h;exact heq (Fin.ext h)
    have hR:=hOther (base+2*(row.val*N+col.val))
      (fun i hi => off_diagonal_not_diagonal base N row.val col.val i hVal col.isLt hi)
    have hI:=hOther (base+2*(row.val*N+col.val)+1)
      (fun i _ => imaginary_not_diagonal base N (row.val*N+col.val) i)
    simp only [Matrix.one_apply,if_neg heq]
    apply Complex.ext
    · change final (base+2*(row.val*N+col.val))=0
      exact hR.trans hZr0
    · change final (base+2*(row.val*N+col.val)+1)=0
      exact hI.trans hZi0

end NLARootSeedIdentityMachine
end

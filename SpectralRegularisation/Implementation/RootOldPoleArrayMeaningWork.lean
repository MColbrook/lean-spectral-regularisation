module

public import SpectralRegularisation.Implementation.RootSeedDualRowsMeaningWork

@[expose] public section

/-! Exact complex-matrix meanings for the attributed ordinary copy and
real-weighted AXPY kernels. These bridges add no arithmetic opcode or
successful-execution premise to the final physical caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleArrayMeaning
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAPolynomialDegree Matrix
  NLARootSeedDualRowsMeaning

theorem flat_index_lt {n : ℕ} (i j : Fin n) : i.val*n+j.val < n*n := by
  have hRow:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.is_lt)
  nlinarith only [hRow,j.is_lt]

theorem copy_matrix (n source target : ℕ) (before after : ℕ → ℝ)
    (hWords : ∀ j,j < n*n →
      NLAPolynomialDegree.readComplex after target j=NLAPolynomialDegree.readComplex before source j) :
    readMatrix after target n=readMatrix before source n := by
  ext i j
  rw [readMatrix_entry,readMatrix_entry]
  exact hWords (i.val*n+j.val) (flat_index_lt i j)

theorem square_outside_rows (n base address : ℕ)
    (h : address < base ∨ base+2*(n*n) ≤ address) :
    ∀ r,r < n → address < base+2*n*r ∨ base+2*n*r+2*n ≤ address := by
  intro r hr
  rcases h with hLow|hHigh
  · exact Or.inl (lt_of_lt_of_le hLow (Nat.le_add_right _ _))
  · apply Or.inr
    have hRow:=Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt hr)
    nlinarith only [hRow,hHigh]

theorem axpy_matrix (n source target : ℕ) (before after : ℕ → ℝ) (alpha : ℝ)
    (hWords : ∀ r,r < n → ∀ j,j < 2*n →
      after (target+2*n*r+j)=before (target+2*n*r+j)+alpha*before (source+2*n*r+j)) :
    readMatrix after target n=readMatrix before target n+(alpha:ℂ) • readMatrix before source n := by
  ext i j
  rw [readMatrix_entry,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    readMatrix_entry,readMatrix_entry]
  apply Complex.ext <;>
    simp only [NLAPolynomialDegree.readComplex,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  · change after (target+2*(i.val*n+j.val))=
      before (target+2*(i.val*n+j.val))+alpha*before (source+2*(i.val*n+j.val))
    have hTarget : target+2*(i.val*n+j.val)=target+2*n*i.val+2*j.val := by ring
    have hSource : source+2*(i.val*n+j.val)=source+2*n*i.val+2*j.val := by ring
    rw [hTarget,hSource]
    exact hWords i.val i.is_lt (2*j.val) (by omega)
  · change after (target+2*(i.val*n+j.val)+1)=
      before (target+2*(i.val*n+j.val)+1)+alpha*before (source+2*(i.val*n+j.val)+1)
    have hTarget : target+2*(i.val*n+j.val)+1=target+2*n*i.val+(2*j.val+1) := by ring
    have hSource : source+2*(i.val*n+j.val)+1=source+2*n*i.val+(2*j.val+1) := by ring
    rw [hTarget,hSource]
    exact hWords i.val i.is_lt (2*j.val+1) (by omega)

end NLARootOldPoleArrayMeaning
end

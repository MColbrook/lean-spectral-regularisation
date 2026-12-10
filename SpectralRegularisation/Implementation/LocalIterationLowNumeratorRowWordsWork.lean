module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCopyBackCallsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologMeaningWork

@[expose] public section

/-! Exact matrix-column meaning of a physical conjugate/copyback row.
Rows remain in their original order; every other column is preserved by
ordinary disjoint-address reasoning, including zero-dimensional cases. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorRowWords
open NLAPolynomialDegree NLALocalIterationLowNumeratorPrologMeaning

theorem other_row_address (B d j k i o : ℕ) (hkj : k≠j) (hi : i < d) (ho : o <= 1) :
    B+2*(k*d+i)+o < B+2*(j*d) ∨ B+2*(j*d)+2*d <= B+2*(k*d+i)+o := by
  rcases lt_or_gt_of_ne hkj with hk|hk
  · have h:=Nat.mul_le_mul_right d (Nat.succ_le_of_lt hk)
    left
    nlinarith only [h,hi,ho]
  · have h:=Nat.mul_le_mul_right d (Nat.succ_le_of_lt hk)
    right
    nlinarith only [h,Nat.zero_le i,Nat.zero_le o]

theorem array_update {d r : ℕ} (B S T : ℕ) (j : Fin r) (old new : ℕ → ℝ)
    (hWords : ∀ i : ℕ,i < d → readComplex new (B+2*(j.val*d)) i=star (readComplex old S i))
    (hMemory : ∀ a,(a < T ∨ T+2*d <= a) →
      (a < B+2*(j.val*d) ∨ B+2*(j.val*d)+2*d <= a) → new a=old a)
    (hBasis : B+2*r*d <= T) :
    basisArray d r B new=Matrix.updateCol (basisArray d r B old) j (fun i=>readComplex old S i.val) := by
  funext i k
  by_cases hk : k=j
  · subst k
    have w:=(NLAGeneralRectangularProductWords.read_shift new B (j.val*d) i.val).symm.trans (hWords i.val i.isLt)
    have hs:=congrArg star w
    simpa [basisArray,Matrix.updateCol] using hs
  · have hkj : k.val≠j.val:=fun he=>hk (Fin.ext he)
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) hBasis
    have hSame : readComplex new B (k.val*d+i.val)=readComplex old B (k.val*d+i.val) := by
      apply Complex.ext
      · exact hMemory _ (Or.inl (by omega))
          (by simpa only [Nat.add_zero] using other_row_address B d j.val k.val i.val 0 hkj i.isLt (by decide))
      · exact hMemory _ (Or.inl (by omega)) (other_row_address B d j.val k.val i.val 1 hkj i.isLt (by decide))
    simpa [basisArray,Matrix.updateCol,hk] using congrArg star hSame

end NLALocalIterationLowNumeratorRowWords
end

module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantAlgebraDraftWork

@[expose] public section

/-! The algebra used by the actual pivot loops. These mathematical transformations are proof
ghosts, never machine opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open Matrix

theorem swapRows_partialUpper {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j p : Fin k) (hjp : j.val ≤ p.val) (hUpper : PartialUpper j.val A) :
    PartialUpper j.val (swapRows A j p) := by
  intro i col hc hci
  by_cases hij : i=j
  · subst i
    simpa [swapRows] using hUpper p col hc (by omega)
  · by_cases hip : i=p
    · subst i
      simpa [swapRows] using hUpper j col hc hc
    · simpa [swapRows,Equiv.swap_apply_of_ne_of_ne hij hip] using hUpper i col hc hci

theorem swapRows_pivot {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (j p : Fin k) :
    swapRows A j p j j=A p j := by simp [swapRows]

theorem swapRows_previous_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j p i : Fin k) (hjp : j.val ≤ p.val) (hi : i.val < j.val) :
    swapRows A j p i=A i := by
  have hij : i ≠ j := by intro h;subst i;omega
  have hip : i ≠ p := by intro h;subst i;omega
  funext col
  change A (Equiv.swap j p i) col=A i col
  rw [Equiv.swap_apply_of_ne_of_ne hij hip]

theorem subtractRow_partialUpper {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j i : Fin k) (hji : j.val < i.val) (c : ℂ) (hUpper : PartialUpper j.val A) :
    PartialUpper j.val (subtractRow A i j c) := by
  intro row col hc hcr
  by_cases hi : row=i
  · subst row
    simp only [subtractRow,Matrix.updateRow_self,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [hUpper i col hc (by omega),hUpper j col hc hc]
    simp
  · simpa [subtractRow,Matrix.updateRow_ne hi] using hUpper row col hc hcr

theorem subtractRow_previous_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j i row : Fin k) (hji : j.val < i.val) (hr : row.val ≤ j.val) (c : ℂ) :
    subtractRow A i j c row=A row := by
  have hri : row ≠ i := by intro h;subst row;omega
  simp [subtractRow,Matrix.updateRow_ne hri]

theorem partialUpper_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j : Fin k) (hUpper : PartialUpper j.val A)
    (hColumn : ∀ i : Fin k,j.val < i.val → A i j=0) :
    PartialUpper (j.val+1) A := by
  intro row col hc hcr
  by_cases hOld : col.val < j.val
  · exact hUpper row col hOld hcr
  · have heq : col=j := Fin.ext (by omega)
    subst col
    exact hColumn row hcr

theorem pivot_normSq_ne_zero (z : ℂ) (hz : z ≠ 0) : z.re*z.re+z.im*z.im ≠ 0 := by
  intro h
  have hr : z.re=0 := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have hi : z.im=0 := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  exact hz (Complex.ext hr hi)

end NLAExactPivotDeterminantDraft

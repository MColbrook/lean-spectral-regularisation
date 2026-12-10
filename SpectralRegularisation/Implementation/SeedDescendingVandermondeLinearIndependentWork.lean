module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Independence of descending Vandermonde columns from distinct node words.
Reuses Mathlib's Vandermonde injectivity theorem by Anne Baanen and Peter Nelson,
and Mathlib's equivalence between independent columns and matrix units.
Only the reversal of the power coordinate is proved here. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeLinearIndependent
open NLASeedEigenvectorDirectMeaning NLAComplexSelectionMemory

theorem descending_columns_linearIndependent (memory : ℕ → ℝ) (nodes n : ℕ)
    (hDistinct : Function.Injective (fun j : Fin n=>word memory nodes j.val)) :
    LinearIndependent ℂ (fun j : Fin n=>fun i : Fin n=>descendingMatrix memory nodes n i j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hz : c=0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hDistinct (by
    intro i
    have hrev : n-1-i.rev.val=i.val := by
      change n-1-(n-(i.val+1))=i.val
      omega
    have h:=congrFun hc i.rev
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,descendingMatrix,hrev,smul_eq_mul] using h)
  exact congrFun hz j

theorem descending_isUnit (memory : ℕ → ℝ) (nodes n : ℕ)
    (hDistinct : Function.Injective (fun j : Fin n=>word memory nodes j.val)) :
    IsUnit (descendingMatrix memory nodes n) :=
  Matrix.linearIndependent_col_iff_isUnit.mp (descending_columns_linearIndependent memory nodes n hDistinct)

theorem product_isUnit (memory : ℕ → ℝ) (nodes n : ℕ) (left : Matrix (Fin n) (Fin n) ℂ)
    (hLeft : IsUnit left)
    (hDistinct : Function.Injective (fun j : Fin n=>word memory nodes j.val)) :
    IsUnit (left*descendingMatrix memory nodes n) :=
  hLeft.mul (descending_isUnit memory nodes n hDistinct)

theorem product_columns_linearIndependent (memory : ℕ → ℝ) (nodes n : ℕ) (left : Matrix (Fin n) (Fin n) ℂ)
    (hLeft : IsUnit left)
    (hDistinct : Function.Injective (fun j : Fin n=>word memory nodes j.val)) :
    LinearIndependent ℂ (fun j : Fin n=>fun i : Fin n=>(left*descendingMatrix memory nodes n) i j) :=
  Matrix.linearIndependent_cols_of_isUnit (product_isUnit memory nodes n left hLeft hDistinct)

end NLASeedDescendingVandermondeLinearIndependent
end

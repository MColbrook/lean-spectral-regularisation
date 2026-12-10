module

public import SpectralRegularisation.Implementation.RootSeedAdjugateCoefficientIdentityWork

@[expose] public section

/-! Exact row interpolation against the cyclic adjugate polynomial column.
This is the algebraic coefficient solve; perturbation size and physical RAM
execution are separate obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowInterpolation
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedAdjugatePolynomial NLARootSeedAdjugateCoefficientIdentity
open NLARootSeedCoefficientMatrix NLARootSeedKrylov NLARootSeedCharacteristicSolve

def descendingDifference {n : ℕ} (H : CMatrix n) (f : ℂ[X]) : Fin n → ℂ :=
  fun j => H.charpoly.coeff (n-1-j.val)-f.coeff (n-1-j.val)

def correctionRow {n : ℕ} (H : CMatrix n) (f : ℂ[X]) : Fin n → ℂ :=
  descendingDifference H f ᵥ* (candidateCoefficientMatrix H)⁻¹

def rowPolynomial {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) : ℂ[X] :=
  ∑ i, C (ell i)*((Matrix.adjugate (Matrix.charmatrix H)) i ⟨0,hpos⟩)

theorem adjugate_column_coefficient_ge {n : ℕ} (H : CMatrix n) (hpos : 0<n)
    (row : Fin n) (j : ℕ) (hj : n≤j) :
    ((Matrix.adjugate (Matrix.charmatrix H)) row ⟨0,hpos⟩).coeff j=0 := by
  have hh:=congrArg (fun M : CMatrix n => M row ⟨0,hpos⟩)
    (adjugatePolynomial_coefficient H j)
  rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty] at hh
  simpa only [adjugatePolynomial,matPolyEquiv_coeff_apply,Matrix.zero_apply] using hh

theorem correctionRow_solves {n : ℕ} (H : CMatrix n) (f : ℂ[X])
    (hUnit : IsUnit (krylovMatrix H)) :
    correctionRow H f ᵥ* candidateCoefficientMatrix H=descendingDifference H f := by
  have hdet:= (Matrix.isUnit_iff_isUnit_det _).mp (candidateCoefficientMatrix_isUnit H hUnit)
  rw [correctionRow,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hdet,Matrix.vecMul_one]

theorem rowPolynomial_eq_difference {n : ℕ} (H : CMatrix n) (hpos : 0<n)
    (f : ℂ[X]) (hf : f.Monic) (hDegree : f.natDegree=n) (ell : Fin n → ℂ)
    (hRow : ell ᵥ* candidateCoefficientMatrix H=descendingDifference H f) :
    rowPolynomial H hpos ell=H.charpoly-f := by
  ext k
  simp only [rowPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_sub]
  by_cases hk : k<n
  · let col : Fin n:=⟨n-1-k,by omega⟩
    have hcol : n-1-col.val=k := by dsimp [col]; omega
    have he:=congrFun hRow col
    calc
      _ = ∑i,ell i*candidateCoefficientMatrix H i col := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        simpa only [hcol] using (candidate_entry_eq_adjugate_coefficient H hpos i col).symm
      _ = _ := by simpa only [Matrix.vecMul,dotProduct,descendingDifference,hcol] using he
  · have hadj (i : Fin n) := adjugate_column_coefficient_ge H hpos i k (by omega)
    simp only [hadj,mul_zero,Finset.sum_const_zero]
    by_cases hkn : k=n
    · subst k
      have htop : f.coeff n=1 := by simpa only [hDegree] using hf.coeff_natDegree
      simp only [charpoly_top_coefficient,htop,sub_self]
    · have hlt : n<k := by omega
      have hp : H.charpoly.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using hlt)
      have hq : f.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa only [hDegree] using hlt)
      simp only [hp,hq,sub_self]

theorem correctionRow_polynomial_eq {n : ℕ} (H : CMatrix n) (hpos : 0<n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic) (hDegree : f.natDegree=n) :
    rowPolynomial H hpos (correctionRow H f)=H.charpoly-f :=
  rowPolynomial_eq_difference H hpos f hf hDegree _ (correctionRow_solves H f hUnit)

end NLARootSeedRowInterpolation
end

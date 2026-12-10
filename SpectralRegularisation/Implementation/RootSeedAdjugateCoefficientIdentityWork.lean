module

public import SpectralRegularisation.Implementation.RootSeedAdjugatePolynomialWork

@[expose] public section

/-! Descending coefficient identity for the explicit seed matrix V*T.
All finite-index changes are proved as bijections; no adjugate identity is
assumed for the candidate matrix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAdjugateCoefficientIdentity
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedAdjugatePolynomial NLARootSeedCoefficientMatrix
open NLARootSeedKrylov NLARootSeedKrylovBounds

theorem adjugate_descending_coefficient {n : ℕ} (H : CMatrix n) (col : Fin n) :
    (adjugatePolynomial H).coeff (n-1-col.val)=
      ∑ j : Fin n, if j.val ≤ col.val then
        H.charpoly.coeff (n+j.val-col.val) • H^j.val else 0 := by
  have hl : (n-1-col.val)+1=n-col.val := by omega
  rw [adjugatePolynomial_coefficient,hl]
  calc
    _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin n => j.val ≤ col.val)),
          H.charpoly.coeff (n+j.val-col.val) • H^j.val := by
      apply Finset.sum_bij (fun i hi => (⟨i-(n-col.val),by
        have hh:=Finset.mem_Icc.mp hi
        omega⟩ : Fin n))
      · intro i hi
        have hh:=Finset.mem_Icc.mp hi
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        omega
      · intro i hi j hj hij
        have hhi:=Finset.mem_Icc.mp hi
        have hhj:=Finset.mem_Icc.mp hj
        have hv:=congrArg Fin.val hij
        dsimp at hv
        omega
      · intro j hj
        have hh: j.val ≤ col.val := (Finset.mem_filter.mp hj).2
        refine ⟨n-col.val+j.val,?_,?_⟩
        · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · apply Fin.ext
          dsimp
          omega
      · intro i hi
        have hh:=Finset.mem_Icc.mp hi
        have he : n+(i-(n-col.val))-col.val=i := by omega
        simp only [he]
    _ = _ := by rw [Finset.sum_filter]

theorem candidate_entry_eq_adjugate_coefficient {n : ℕ} (H : CMatrix n)
    (hpos : 0<n) (row col : Fin n) :
    candidateCoefficientMatrix H row col=
      ((Matrix.adjugate (Matrix.charmatrix H)) row ⟨0,hpos⟩).coeff (n-1-col.val) := by
  have hh:=congrArg (fun M : CMatrix n => M row ⟨0,hpos⟩)
    (adjugate_descending_coefficient H col)
  simp only [adjugatePolynomial,matPolyEquiv_coeff_apply,Matrix.sum_apply,
    ite_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
  rw [candidateCoefficientMatrix,Matrix.mul_apply,hh]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hc : j.val ≤ col.val
  · simp only [coefficientUpper,if_pos hc,krylovMatrix]
    rw [krylov_apply_eq_pow_entry H j.val row hpos]
    exact mul_comm _ _
  · simp [coefficientUpper,hc]

end NLARootSeedAdjugateCoefficientIdentity
end

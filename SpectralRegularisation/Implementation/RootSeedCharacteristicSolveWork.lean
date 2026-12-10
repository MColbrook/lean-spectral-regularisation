module

public import SpectralRegularisation.Implementation.RootSeedKrylovWork
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-! The actual Krylov coefficient solve returns the characteristic polynomial.
This uses Mathlib's Cayley--Hamilton theorem, monicity and polynomial evaluation,
rather than assuming a characteristic polynomial or a companion-matrix oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicSolve
open DeterministicSpectralRegularisation Matrix NLARootSeedKrylov

def recurrenceCoefficients {n : ℕ} (H : CMatrix n) : Fin n → ℂ :=
  ((krylovMatrix H)⁻¹).mulVec (krylovVector H n)

theorem charpoly_top_coefficient {n : ℕ} (H : CMatrix n) :
    H.charpoly.coeff n=1 := by
  simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
    (Matrix.charpoly_monic H).coeff_natDegree

theorem charpoly_matrix_relation {n : ℕ} (H : CMatrix n) :
    (∑i : Fin n, H.charpoly.coeff i.val • H^i.val)+H^n=0 := by
  have hh := Matrix.aeval_self_charpoly H
  rw [Polynomial.aeval_eq_sum_range] at hh
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at hh
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => H.charpoly.coeff i • H^i) (n+1)] at hh
  rw [Fin.sum_univ_castSucc] at hh
  simpa [charpoly_top_coefficient H] using hh

theorem krylov_mulVec_eq_sum {n : ℕ} (H : CMatrix n) (a : Fin n → ℂ) :
    (krylovMatrix H).mulVec a=∑i : Fin n, a i • krylovVector H i.val := by
  ext row
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,krylovMatrix]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem charpoly_krylov_relation {n : ℕ} (H : CMatrix n) :
    krylovVector H n+(krylovMatrix H).mulVec (fun i => H.charpoly.coeff i.val)=0 := by
  have hh := congrArg (fun A : CMatrix n => A.mulVec (firstCoordinate n))
    (charpoly_matrix_relation H)
  simp only [Matrix.add_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.zero_mulVec] at hh
  simp_rw [← krylovVector_eq_pow_mulVec] at hh
  rw [krylov_mulVec_eq_sum]
  simpa only [add_comm] using hh

theorem recurrenceCoefficients_eq {n : ℕ} (H : CMatrix n)
    (hUnit : IsUnit (krylovMatrix H)) :
    recurrenceCoefficients H=(fun i => -H.charpoly.coeff i.val) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hrel := charpoly_krylov_relation H
  have hv : krylovVector H n=
      -((krylovMatrix H).mulVec (fun i => H.charpoly.coeff i.val)) := by
    calc
      krylovVector H n=
          (krylovVector H n+(krylovMatrix H).mulVec (fun i => H.charpoly.coeff i.val))-
            (krylovMatrix H).mulVec (fun i => H.charpoly.coeff i.val) := by abel
      _ = _ := by rw [hrel,zero_sub]
  unfold recurrenceCoefficients
  rw [hv,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet,Matrix.one_mulVec]
  funext i
  rfl

theorem stored_coefficient {n : ℕ} (H : CMatrix n)
    (hUnit : IsUnit (krylovMatrix H)) (j : ℕ) (hj : j≤n) :
    (if h : j<n then -recurrenceCoefficients H ⟨j,h⟩ else (1:ℂ))=
      H.charpoly.coeff j := by
  by_cases h : j<n
  · simp [h,recurrenceCoefficients_eq H hUnit]
  · have heq : j=n := by omega
    subst j
    simp [charpoly_top_coefficient H]

end NLARootSeedCharacteristicSolve
end

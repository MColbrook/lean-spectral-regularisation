module

public import SpectralRegularisation.Implementation.RootSeedRowInterpolationWork

@[expose] public section

/-! The computed coefficient matrix evaluates to the conventional adjugate
column and makes that column nonzero at every complex number.
Polynomial evaluation and injectivity of nonsingular matrix mulVec reuse
the pinned Mathlib proofs; no eigenvector nonvanishing oracle is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAdjugateEvaluation
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedKrylov NLARootSeedCoefficientMatrix
open NLARootSeedAdjugateCoefficientIdentity NLARootSeedRowInterpolation

def descendingPowers (n : ℕ) (z : ℂ) : Fin n→ℂ :=
  fun j=>z^(n-1-j.val)

def adjugateColumn {n : ℕ} (H : CMatrix n) (hpos : 0 < n) (z : ℂ) : Fin n→ℂ :=
  fun row=>(((Matrix.adjugate (Matrix.charmatrix H)) row ⟨0,hpos⟩).eval z)

theorem sum_descending {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ→α) :
    (∑j : Fin n,f (n-1-j.val))=∑j : Fin n,f j.val := by
  apply Finset.sum_bij (fun i _=>(⟨n-1-i.val,by omega⟩ : Fin n))
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    apply Fin.ext
    have he:=congrArg Fin.val hij
    dsimp at he
    omega
  · intro j hj
    refine ⟨⟨n-1-j.val,by omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    dsimp
    omega
  · intro i hi
    rfl

theorem adjugateColumn_eq_coefficient_mulVec {n : ℕ} (H : CMatrix n)
    (hpos : 0 < n) (z : ℂ) :
    adjugateColumn H hpos z=
      (candidateCoefficientMatrix H).mulVec (descendingPowers n z) := by
  funext row
  let p : ℂ[X]:=(Matrix.adjugate (Matrix.charmatrix H)) row ⟨0,hpos⟩
  have hd : p.natDegree < n := by
    by_cases hz : p=0
    · simpa [hz] using hpos
    · by_contra hh
      have hc:=adjugate_column_coefficient_ge H hpos row p.natDegree (by omega)
      have hl : p.leadingCoeff=0 := by simpa [p] using hc
      exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hl
  change p.eval z=∑j : Fin n,candidateCoefficientMatrix H row j*descendingPowers n z j
  rw [Polynomial.eval_eq_sum_range' hd,
    ←Fin.sum_univ_eq_sum_range (fun i=>p.coeff i*z^i) n,
    ←sum_descending n (fun i=>p.coeff i*z^i)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [candidate_entry_eq_adjugate_coefficient H hpos row j]
  rfl

theorem descendingPowers_ne_zero (n : ℕ) (hpos : 0 < n) (z : ℂ) :
    descendingPowers n z≠0 := by
  intro hz
  have he:=congrFun hz (⟨n-1,by omega⟩ : Fin n)
  simpa [descendingPowers] using he

theorem adjugateColumn_ne_zero {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (z : ℂ) :
    adjugateColumn H hpos z≠0 := by
  have hR:=candidateCoefficientMatrix_isUnit H hUnit
  have hinj:=Matrix.mulVec_injective_iff_isUnit.mpr hR
  intro hz
  apply descendingPowers_ne_zero n hpos z
  apply hinj
  rw [←adjugateColumn_eq_coefficient_mulVec H hpos z,hz,Matrix.mulVec_zero]

end NLARootSeedAdjugateEvaluation
end

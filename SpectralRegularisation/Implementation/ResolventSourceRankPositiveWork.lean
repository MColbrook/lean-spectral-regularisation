module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAResolventSourceRankPositive
open Matrix NLAResolventTrueVectors NLAResolventVectorAlgebra
open NLAResolventDeterminantDerivative NLAResolventVectorDifferentiation
open scoped BigOperators

theorem update_ne_zero {n r s : ℕ} (D : SourceData n r s) : D.Q*D.F*D.Sᴴ≠0 := by
  classical
  intro hz
  let i : Fin n:=⟨0,by have hn:=D.dimension;omega⟩
  have hChar:=original_charpoly_eq_coordinates D.B D.X₀ D.W₀ D.eigenvals D.Q D.F D.S D.inverse D.matrix
  have hRoot : (D.μ i • (1 : Matrix (Fin n) (Fin n) ℂ)-
      (Matrix.diagonal D.eigenvals+D.Q*D.F*D.Sᴴ)).det=0 := by
    rw [←characteristic_eval,←hChar]
    exact current_root D i
  rw [hz,add_zero] at hRoot
  have hd : D.μ i • (1 : Matrix (Fin n) (Fin n) ℂ)-Matrix.diagonal D.eigenvals=
      Matrix.diagonal (fun j=>D.μ i-D.eigenvals j) := by
    ext j k
    by_cases h : j=k
    · subst k;simp
    · simp [h,Matrix.diagonal_apply_ne _ h]
  rw [hd,Matrix.det_diagonal] at hRoot
  have hn : (∏ j : Fin n,(D.μ i-D.eigenvals j))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>sub_ne_zero.mpr (D.away i j))
  exact hn hRoot

theorem ranks_positive {n r s : ℕ} (D : SourceData n r s) : 0<r ∧ 0<s := by
  classical
  constructor
  · by_contra hr
    have hr0 : r=0 := by omega
    haveI : IsEmpty (Fin r):=⟨fun i=>by have hi:=i.isLt;omega⟩
    apply update_ne_zero D
    have hq : D.Q*D.F=0 := by ext i j;simp [Matrix.mul_apply]
    simp [hq]
  · by_contra hs
    have hs0 : s=0 := by omega
    haveI : IsEmpty (Fin s):=⟨fun i=>by have hi:=i.isLt;omega⟩
    apply update_ne_zero D
    have hf : D.F*D.Sᴴ=0 := by ext i j;simp [Matrix.mul_apply]
    rw [Matrix.mul_assoc,hf,Matrix.mul_zero]

end NLAResolventSourceRankPositive

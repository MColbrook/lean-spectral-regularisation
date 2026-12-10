module

public import SpectralRegularisation.Implementation.RootOldPolePhysicalSourceWork

@[expose] public section

/-! Proof-side alignment with an actual matched root family. No machine
permutation or true-root oracle is introduced. Root membership follows
from the two factorizations of the same characteristic polynomial.
All stored matrices, original H and Gram data are unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleMatchedSource
open DeterministicSpectralRegularisation NLAResolventTrueVectors Polynomial
open scoped BigOperators

theorem factor_root_member {n r s : ℕ} (D : SourceData n r s) (values : Fin n → ℂ)
    (hFactor : D.B.charpoly=∏ i,(X-C (values i))) (i : Fin n) :
    ∃ j,D.μ j=values i := by
  classical
  have hRoot : D.B.charpoly.eval (values i)=0 := by
    rw [hFactor,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [D.factor,Polynomial.eval_prod] at hRoot
  obtain ⟨j,hj,hZero⟩:=Finset.prod_eq_zero_iff.mp hRoot
  refine ⟨j,?_⟩
  have heq : values i-D.μ j=0 := by
    simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using hZero
  exact (sub_eq_zero.mp heq).symm

theorem exists_aligned_source {n r s : ℕ} (D : SourceData n r s) (values : Fin n → ℂ)
    (hFactor : D.B.charpoly=∏ i,(X-C (values i))) :
    ∃ D' : SourceData n r s,
      D'.μ=values ∧ D'.B=D.B ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀ ∧
      D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧
      D'.H=D.H ∧ D'.γR=D.γR ∧ D'.γL=D.γL := by
  classical
  have hInjective : Function.Injective values := by
    have hs:=D.simple
    rw [hFactor] at hs
    exact hs.injective_of_prod_X_sub_C
  let D' : SourceData n r s := {D with
    μ:=values
    factor:=hFactor
    gaps:=by
      intro i j hij
      obtain ⟨a,ha⟩:=factor_root_member D values hFactor i
      obtain ⟨b,hb⟩:=factor_root_member D values hFactor j
      have hab : a≠b := by
        intro heq
        apply hij
        apply hInjective
        rw [←ha,←hb,heq]
      rw [←ha,←hb]
      exact D.gaps a b hab
    away:=by
      intro i j
      obtain ⟨a,ha⟩:=factor_root_member D values hFactor i
      rw [←ha]
      exact D.away a j
    referenceDistances:=by
      intro i j
      obtain ⟨a,ha⟩:=factor_root_member D values hFactor i
      rw [←ha]
      exact D.referenceDistances a j }
  exact ⟨D',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem matched_queries_away {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (hz : ∀ i,‖z i-D.μ i‖ ≤ D.H⁻¹^(60*n)) : ∀ i j,z i≠D.eigenvals j := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hInv0 : 0 < D.H⁻¹ := inv_pos.mpr hHp
  have hInv1 : D.H⁻¹ < 1 := by
    exact (inv_lt_one₀ hHp).mpr (by linarith [D.H_large])
  have hPower : D.H⁻¹^(60*n) ≤ D.H⁻¹^2 :=
    pow_le_pow_of_le_one hInv0.le hInv1.le (by have:=D.dimension;omega)
  have hSquare : D.H⁻¹^2 < D.H⁻¹ := by
    have hs:=mul_lt_mul_of_pos_left hInv1 hInv0
    nlinarith only [hs]
  have hTiny : D.H⁻¹^(60*n) < D.H⁻¹ := hPower.trans_lt hSquare
  intro i j heq
  have hGapPos : 0 < ‖D.μ i-D.eigenvals j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (D.away i j))
  have hGap : D.H⁻¹ ≤ ‖D.μ i-D.eigenvals j‖ :=
    (inv_le_comm₀ hGapPos hHp).mp (D.referenceDistances i j)
  have hNear : ‖D.μ i-D.eigenvals j‖ ≤ D.H⁻¹^(60*n) := by
    rw [←heq,norm_sub_rev]
    exact hz i
  exact (not_le_of_gt hTiny) (hGap.trans hNear)

end NLARootOldPoleMatchedSource
end

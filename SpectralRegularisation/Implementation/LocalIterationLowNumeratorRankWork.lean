module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGramWork
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! Finite rank identification for the actually compacted factor.
Reuses Mathlib's orthogonal nonzero-family independence and finite span
dimension theorems. These conditional algebraic facts are not a supplied
rank or decomposition at the raw producer boundary. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open scoped BigOperators
open WithLp

def columnEuclidean {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ) (j : Fin q) :
    EuclideanSpace ℂ (Fin d) := toLp 2 (fun i => U i j)

theorem columnEuclidean_inner {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ) (i j : Fin q) :
    inner ℂ (columnEuclidean U i) (columnEuclidean U j)=columnPairing U i j := by
  simp [columnEuclidean,columnPairing,PiLp.inner_apply,RCLike.inner_apply',mul_comm]

theorem columnEuclidean_norm_sq {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ) (j : Fin q) :
    ‖columnEuclidean U j‖^2=columnSquare U j := by
  simp [columnEuclidean,EuclideanSpace.norm_sq_eq,columnSquare,Complex.normSq_eq_norm_sq]

theorem columns_linearIndependent {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0)
    (hPositive : ∀ j,0 < columnSquare U j) :
    LinearIndependent ℂ (fun j : Fin q => fun i : Fin d => U i j) := by
  have hE : LinearIndependent ℂ (columnEuclidean U) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro j hz
      have h:=columnEuclidean_norm_sq U j
      rw [hz,norm_zero,zero_pow (by decide)] at h
      exact (ne_of_gt (hPositive j)) h.symm
    · intro i j hij
      rw [columnEuclidean_inner]
      exact hOrthogonal i j hij
  let e : EuclideanSpace ℂ (Fin d) ≃ₗ[ℂ] (Fin d → ℂ):=WithLp.linearEquiv 2 ℂ _
  have hm:=hE.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  simpa only [e,Function.comp_def,LinearEquiv.coe_coe,WithLp.coe_linearEquiv,
    columnEuclidean,WithLp.ofLp_toLp] using hm

theorem columnSpace_factor_le {d r q : ℕ} (A : Matrix (Fin d) (Fin r) ℂ)
    (U : Matrix (Fin d) (Fin q) ℂ) (H : Matrix (Fin q) (Fin r) ℂ)
    (hFactor : A=U*H) : columnSpace A <= columnSpace U := by
  unfold columnSpace
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hEq : (fun i : Fin d => A i j)=∑ k : Fin q,H k j • (fun i : Fin d => U i k) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hFactor,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  change (fun i : Fin d => A i j)∈Submodule.span ℂ (Set.range (fun k : Fin q => fun i : Fin d => U i k))
  rw [hEq]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

theorem columnRank_eq_of_factor {d r q : ℕ} (A : Matrix (Fin d) (Fin r) ℂ)
    (U : Matrix (Fin d) (Fin q) ℂ) (H : Matrix (Fin q) (Fin r) ℂ)
    (hFactor : A=U*H) (hSpan : ∀ j,(fun i : Fin d => U i j)∈columnSpace A)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0)
    (hPositive : ∀ j,0 < columnSquare U j) : columnRank A=q := by
  have hSpaces : columnSpace A=columnSpace U := by
    apply le_antisymm (columnSpace_factor_le A U H hFactor)
    unfold columnSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hSpan j
  unfold columnRank
  rw [hSpaces]
  simpa only [columnSpace,Fintype.card_fin] using!
    (finrank_span_eq_card (columns_linearIndependent U hOrthogonal hPositive))

theorem columnRank_le {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) :
    columnRank A <= min d r := by
  have hD : columnRank A <= d := by
    simpa [columnRank] using (Submodule.finrank_le (columnSpace A))
  have hR : columnRank A <= r := by
    simpa only [columnRank,columnSpace,Set.finrank,Fintype.card_fin] using!
      (finrank_range_le_card (R:=ℂ) (fun j : Fin r => fun i : Fin d => A i j))
  exact Nat.le_min.mpr ⟨hD,hR⟩

end NLALocalIterationLowNumeratorFactorization
end

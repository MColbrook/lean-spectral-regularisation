module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGroupFactorsWork
public import SpectralRegularisation.Implementation.RootBatchComputedThinMagnitudeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLALocalIterationLowNumeratorFactorization
open scoped Matrix.Norms.L2Operator BigOperators

theorem compacted_gram {n r:ℕ} (Q:Matrix (Fin n) (Fin r) ℂ)
    (orth:∀ i j,i≠j → columnPairing Q i j=0):
    Qᴴ*Q=diagonal (fun i=>(columnSquare Q i:ℂ)):=by
  ext i j
  by_cases eq:i=j
  · subst j;rw [Matrix.diagonal_apply_eq,Matrix.mul_apply]
    unfold columnSquare
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    change star (Q k i)*Q k i=_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  · rw [Matrix.diagonal_apply_ne _ eq]
    exact orth i j eq

theorem compacted_opNorm {n r:ℕ} (Q:Matrix (Fin n) (Fin r) ℂ)
    (gram:Qᴴ*Q=diagonal (fun i=>(columnSquare Q i:ℂ))) (upper:∀ i,columnSquare Q i≤1):‖Q‖≤1:=by
  have cap:‖Qᴴ*Q‖≤1:=by
    rw [gram,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)≤1)).mpr
    intro i
    have z:0≤columnSquare Q i:=Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z];exact upper i
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at cap
  nlinarith only [cap,norm_nonneg Q]
end NLARootBatch.FactoredPerturbation
end

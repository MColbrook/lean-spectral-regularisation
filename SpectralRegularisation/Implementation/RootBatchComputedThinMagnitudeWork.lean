module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoefficientBoundWork
public import SpectralRegularisation.Implementation.RootBatchConstructGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLALocalIterationLowNumeratorCompactedProgram
  NLALocalIterationLowNumeratorCompactionMeaning NLALocalIterationLowNumeratorFactorization
  NLALocalIterationLowNumeratorGSData NLALocalIterationMixedMomentContraction

/-- Apply the original coefficient-square proof to the factors of the
executed Gram–Schmidt compaction. Every row numerator equals its
denominator times the normalized coordinate. -/
theorem computed_thin_magnitude {a f : MachineState} {q N b : ℕ}
    (result : Result a q f) (c : Fin (a.indices 1)→ℂ) (n1 : 1≤N) (size : a.indices 0≤N)
    (z : ℂ) (poles coord : Fin (a.indices 0)→ℂ)
    (numerator : ∀ i,matApply (sourceMatrix a) c i=(z-poles i)*coord i)
    (distance : ∀ i,‖z-poles i‖≤4)
    (normalized : ∀ i,‖coord i‖≤2*groupScale b) :
    ∀ k : Fin q,‖matApply (H a q f) c k‖≤16*(N:ℝ)*groupScale b :=by
  have sn : 0≤groupScale b:=by unfold groupScale;positivity
  have lower (k : Fin q) : (1/4:ℝ)≤columnSquare (U a q f) k:=by
    rw [←result.factors.norms_actual k];exact (by norm_num : (1/4:ℝ)≤64/81).trans (result.factors.norms_window k).1
  have fact:=coefficient_square_bound (sourceMatrix a) (U a q f) (H a q f) result.factors.factor result.factors.orthogonal lower c
  have entry (i : Fin (a.indices 0)) : Complex.normSq (matApply (sourceMatrix a) c i)≤(8*groupScale b)^2:=by
    rw [Complex.normSq_eq_norm_sq];apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [numerator i,norm_mul]
    have zle:=mul_le_mul (distance i) (normalized i) (norm_nonneg _) (by norm_num : (0:ℝ)≤4)
    linarith only [zle]
  have cap : vectorSquare (matApply (sourceMatrix a) c)≤(a.indices 0:ℝ)*(8*groupScale b)^2:=by
    unfold vectorSquare
    calc
      _ ≤ ∑ _ : Fin (a.indices 0),(8*groupScale b)^2:=Finset.sum_le_sum (fun i _=>entry i)
      _ = _:=by simp
  have dim : (a.indices 0:ℝ)≤N:=by exact_mod_cast size
  have big : (1:ℝ)≤N:=by exact_mod_cast n1
  have ncap : (a.indices 0:ℝ)≤(N:ℝ)^2:=by nlinarith only [big,dim,sq_nonneg ((N:ℝ)-1)]
  have square:=mul_le_mul_of_nonneg_right ncap (sq_nonneg (8*groupScale b))
  intro k
  have elem : Complex.normSq (matApply (H a q f) c k)≤vectorSquare (matApply (H a q f) c):=by
    unfold vectorSquare;exact Finset.single_le_sum (fun i _=>Complex.normSq_nonneg _) (Finset.mem_univ k)
  rw [Complex.normSq_eq_norm_sq] at elem
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [elem,fact,cap,square]
end NLARootBatch.Packed
end

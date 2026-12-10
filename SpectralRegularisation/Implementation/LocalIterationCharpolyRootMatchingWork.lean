module

public import SpectralRegularisation.Implementation.LocalIterationCharpolyRootExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationRootMatchingMathWork
public import SpectralRegularisation.Implementation.LocalIterationRootMatchingPrecisionWork

@[expose] public section

/-! Actual output-word consequences. The exact eigenvalues are proof-side
witnesses obtained from the stored physical matrix, then reindexed by the
proved finite matching. No true-root or permutation oracle is executed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCharpolyRootExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationStoredReference NLALocalIterationCharpolyRootProgram
  NLALocalIterationRootMatchingMath
open scoped BigOperators

theorem Result.word_norm {initial final : MachineState} (h : Result initial final)
    (i : Fin (order initial)) :
    ‖readComplex final.memory (final.indices 96081) i.val‖ ≤ 5/2 := by
  obtain ⟨values,hWords,hNorm,hError⟩:=h.roots
  rw [hWords i.val i.isLt]
  exact hNorm i

theorem Result.word_coefficient_error {initial final : MachineState} (h : Result initial final) :
    NLARootResidualCover.coefficientNorm ((currentMatrix initial).charpoly-
      ∏ i : Fin (order initial),(X-C (readComplex final.memory (final.indices 96081) i.val))) ≤
      (2:ℝ)^order initial*(1/2:ℝ)^bits initial := by
  obtain ⟨values,hWords,hNorm,hError⟩:=h.roots
  have heq : (∏ i : Fin (order initial),(X-C (readComplex final.memory (final.indices 96081) i.val)))=
      ∏ i,(X-C (2*values i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hWords i.val i.isLt]
  rw [heq]
  exact hError

theorem Result.matched_physical_roots {initial final : MachineState} (h : Result initial final)
    (hStored : StoredReference initial) :
    ∃ μ : Fin (order initial) → ℂ,
      (currentMatrix initial).charpoly=∏ i,(X-C (μ i)) ∧
      (∀ i,‖μ i‖ ≤ 2) ∧
      ∀ i,‖readComplex final.memory (final.indices 96081) i.val-μ i‖ ≤
        8*(order initial:ℝ)*
          ((2:ℝ)^order initial*(1/2:ℝ)^bits initial)^((order initial:ℝ)⁻¹) := by
  obtain ⟨a,hA⟩:=current_factorization initial
  let b:Fin (order initial) → ℂ:=fun i=>readComplex final.memory (final.indices 96081) i.val
  let p:ℂ[X]:=(currentMatrix initial).charpoly
  let q:ℂ[X]:=∏ i,(X-C (b i))
  have hNorm (i : Fin (order initial)) : ‖a i‖ ≤ 2 := by
    have hRoot : p.IsRoot (a i) := by
      change ((currentMatrix initial).charpoly).eval (a i)=0
      rw [hA,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ _ hRoot).trans hStored.current_norm
  have hn : 0 < order initial := by have:=hStored.dimension;omega
  obtain ⟨σ,hσ⟩:=coefficient_error_matching_radius_two hn p q (Matrix.charpoly_monic _)
    (NLARootDerivativeCandidates.rootProduct_monic _ b)
    (by simp only [p,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
    (NLARootDerivativeCandidates.rootProduct_natDegree _ b) a b hA rfl hNorm
    ((2:ℝ)^order initial*(1/2:ℝ)^bits initial) h.word_coefficient_error
    (actual_dyadic_error_small _ _ hn hStored.precision)
  refine ⟨fun i=>a (σ.symm i),?_,fun i=>hNorm (σ.symm i),?_⟩
  · rw [hA]
    exact (Equiv.prod_comp (σ.symm : Fin (order initial) ≃ Fin (order initial))
      (fun i=>X-C (a i))).symm
  · intro i
    rw [norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hσ (σ.symm i)

theorem Result.matched_accuracy {initial final : MachineState} (h : Result initial final)
    (hStored : StoredReference initial) (T : ℕ) (H : ℝ) (hH : 0 < H)
    (hN : (order initial:ℝ) ≤ (2:ℝ)^T) (hCap : H ≤ (2:ℝ)^T)
    (hBits : NLALocalIterationRootMatchingPrecision.request (order initial) T ≤ bits initial) :
    ∃ μ : Fin (order initial) → ℂ,
      (currentMatrix initial).charpoly=∏ i,(X-C (μ i)) ∧ (∀ i,‖μ i‖ ≤ 2) ∧
      ∀ i,‖readComplex final.memory (final.indices 96081) i.val-μ i‖ ≤ (H^(60*order initial))⁻¹ := by
  obtain ⟨μ,hFactor,hNorm,hError⟩:=h.matched_physical_roots hStored
  refine ⟨μ,hFactor,hNorm,fun i=>(hError i).trans ?_⟩
  exact NLALocalIterationRootMatchingPrecision.matching_error_le_inverse_power _ _ _
    (by have:=hStored.dimension;omega) H hH hN hCap hBits

end NLALocalIterationCharpolyRootExecution
end


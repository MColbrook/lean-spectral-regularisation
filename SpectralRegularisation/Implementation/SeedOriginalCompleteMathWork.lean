module

public import SpectralRegularisation.Implementation.RootSeedInitialEnvelopeWork
public import SpectralRegularisation.Implementation.RootSeedRealPrecisionExecutionWork

@[expose] public section

/-! Attributed pure consequences of the reviewed seed bounds. These lemmas
use the actual precision-level definition and give the individual basis
and node bounds required by the physical certificate bridge. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalCompleteMath
open Matrix DeterministicSpectralRegularisation NLARootSeedTriangularSubstitutionBounds
  NLARootSeedTriangularSubstitutionDyadic NLARootSeedOriginalCertificate NLARootSeedInitialEnvelope
open scoped BigOperators Matrix.Norms.L2Operator

theorem actual_level_cover (raw : MachineState) :
    64*(raw.indices 0:ℝ)/raw.registers 89 ≤
      (2:ℝ)^(NLARootSeedRealPrecisionExecution.countLevel raw) := by
  simpa only [NLARootSeedRealPrecisionExecution.countLevel,NLARootSeedRealPrecisionExecution.countInput,
    mul_comm] using NLARootRealDyadicCount.ceiling_spec (NLARootSeedRealPrecisionExecution.countInput raw)

theorem individual_bounds {n : ℕ} (hn : 2 ≤ n) (level : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^level)
    (R L U W T S V : CMatrix n) (values : Fin n → ℂ)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127)
    (hT : ‖T‖ ≤ 4) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1) (hVS : V*S=1)
    (hValues : ∀ i,values i=T i i)
    (hPairwise : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    ‖R*U*S‖ ≤ (2:ℝ)^((256*n*level)^8) ∧ ‖V*W*L‖ ≤ (2:ℝ)^((256*n*level)^8) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hGap : ∀ i j : Fin n,i < j → delta/(8*(n:ℝ)) ≤ ‖values j-T i i‖ := by
    intro i j hij
    rw [←hValues i]
    exact hPairwise j i (ne_of_gt hij)
  have hBounds:=inverse_and_condition_bound T S values 4 (delta/(8*(n:ℝ)))
    (by norm_num) (by positivity) hS hOne
    (fun i j=>(NLAResolventCofactorCaps.entry_le_operatorNorm T i j).trans hT) hGap hRecurrence
  have hScale : 1 ≤ scale n 4 (delta/(8*(n:ℝ))) :=
    scale_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity)
  have hV : ‖V‖ ≤ (scale n 4 (delta/(8*(n:ℝ))))^(4*n) := by
    rw [inverse_eq S V hS hOne hVS]
    exact hBounds.2.1
  have hOuter:=individual_composed_bounds R L U W S V _ hScale hR hL hU hW hBounds.1 hV
  have hCap:=condition_cap n level delta hn hd hu hCover
  exact ⟨hOuter.1.trans hCap,hOuter.2.trans hCap⟩

theorem nodes_norm {n : ℕ} (B X Y : CMatrix n) (values : Fin n → ℂ)
    (hYX : Y*X=1) (hB : B=X*Matrix.diagonal values*Y) (hNorm : ‖B‖ ≤ 2) :
    ∀ i,‖values i‖ ≤ 2 := by
  intro i
  have hr : B.charpoly.IsRoot (values i) :=
    (isRoot_of_diagonalization_iff B X Y values hYX hB (values i)).2 ⟨i,rfl⟩
  exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B (values i) hr).trans hNorm

theorem raw_condition_bound {n : ℕ} (hn : 2 ≤ n) (delta : ℝ) (hd : 0 < delta)
    (R L U W T S V : CMatrix n) (values : Fin n → ℂ)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127)
    (hT : ‖T‖ ≤ 4) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1) (hVS : V*S=1)
    (hValues : ∀ i,values i=T i i)
    (hPairwise : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    ‖R*U*S‖*‖V*W*L‖ ≤ (51/50:ℝ)*scale n 4 (delta/(8*(n:ℝ)))^(4*n+1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hGap : ∀ i j : Fin n,i < j → delta/(8*(n:ℝ)) ≤ ‖values j-T i i‖ := by
    intro i j hij
    rw [←hValues i]
    exact hPairwise j i (ne_of_gt hij)
  have hBounds := inverse_and_condition_bound T S values 4 (delta/(8*(n:ℝ)))
    (by norm_num) (by positivity) hS hOne
    (fun i j=>(NLAResolventCofactorCaps.entry_le_operatorNorm T i j).trans hT) hGap hRecurrence
  have hOuter := NLARootSeedOriginalBasis.composed_condition_bound R L U W S V hR hL hU hW
  have hSV : ‖S‖*‖V‖ ≤ scale n 4 (delta/(8*(n:ℝ)))^(4*n+1) := by
    rw [inverse_eq S V hS hOne hVS]
    exact hBounds.2.2
  exact hOuter.trans (mul_le_mul_of_nonneg_left hSV (by norm_num : (0:ℝ) ≤ 51/50))

end NLASeedOriginalCompleteMath
end

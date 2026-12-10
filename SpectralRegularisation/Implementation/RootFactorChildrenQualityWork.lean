module

public import SpectralRegularisation.Implementation.RootFiniteAssemblyWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorOutputWork

@[expose] public section

/-! Pure consequences of the genuine strict factor postcondition and the
coefficient-error postconditions of child calls. bEff denotes coefficient bits;
the prescribed child request is bEff+20*m+20. No child execution is asserted or
assumed as a runtime oracle. ROOT's checked error/rescale/concat APIs are reused
unchanged with zero repeated credit, preserving occurrence multiplicities. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorChildrenQuality
open Polynomial DeterministicSpectralRegularisation NLAPolynomialCoefficientL1
  NLARootFiniteAssembly NLARootCircleNormalizationMath NLARootPrecisionProgram
  NLABalancedRecoveryFactorOutput
open scoped BigOperators

theorem factor_norm_bounds {m k bEff tag source arena : ℕ} (hk : k ≤ m)
    {p F : ℂ[X]} {c : ℂ} {s u : MachineState}
    (O : Output m k bEff tag source arena p F c s u) :
    coeffNorm F ≤ (3:ℝ)^m ∧ coeffNorm (p /ₘ F) ≤ (3:ℝ)^m := by
  have hF:=monic_norm_three k F O.core.inner_monic O.core.inner_degree
    (fun z hz=>le_of_lt (O.core.inner_roots z hz))
  have hG:=monic_norm_three (m-k) (p /ₘ F) O.core.outer_monic O.core.outer_degree
    (fun z hz=>le_of_lt (O.core.outer_roots z hz))
  exact ⟨hF.trans (pow_le_pow_right₀ (by norm_num) hk),
    hG.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m k))⟩

theorem circle_children_quality {m k bEff source arena : ℕ} (hk : k ≤ m)
    {p F : ℂ[X]} {centre : ℂ} {s u : MachineState}
    (O : Output m k bEff 1 source arena p F centre s u)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ)
    (hA : coeffNorm ((∏ i,(X-C (a i)))-normalizedCircle k 0 2 F) ≤
      (1/2:ℝ)^(precisionB m bEff))
    (hB : coeffNorm ((∏ i,(X-C (b i)))-normalizedCircle (m-k) 0 2 (p /ₘ F)) ≤
      (1/2:ℝ)^(precisionB m bEff)) :
    coeffNorm ((∏ i,(X-C (concatValues m k hk (fun i=>2*a i) (fun i=>2*b i) i)))-p)<
      (1/2:ℝ)^bEff := by
  exact rescaled_children_merge m bEff k hk p F (p /ₘ F)
    O.core.inner_monic O.core.inner_degree O.core.outer_monic O.core.outer_degree
    (fun z hz=>le_of_lt (O.core.inner_roots z hz))
    (fun z hz=>le_of_lt (O.core.outer_roots z hz)) a b hA hB (le_of_lt O.core.residual)

theorem normalized_constant_factor (k : ℕ) (c : ℂ) :
    normalizedCircle k 0 2 ((X-C c)^k)=∏ _i:Fin k,(X-C (c/2)) := by
  have h:=NLARootQuerySplit.normalizedCircle_rootProduct (fun _i:Fin k=>c) 0 2 (by norm_num)
  simpa [NLARootQuerySplit.normalizedRoots] using h

theorem cluster_child_quality {m k bEff source arena : ℕ} (hk : k ≤ m)
    {p F : ℂ[X]} {centre : ℂ} {s u : MachineState}
    (O : Output m k bEff 2 source arena p F centre s u)
    (hCluster : F=(X-C centre)^k) (b : Fin (m-k)→ℂ)
    (hB : coeffNorm ((∏ i,(X-C (b i)))-normalizedCircle (m-k) 0 2 (p /ₘ F)) ≤
      (1/2:ℝ)^(precisionB m bEff)) :
    coeffNorm ((∏ i,(X-C (concatValues m k hk (fun _i=>centre) (fun i=>2*b i) i)))-p)<
      (1/2:ℝ)^bEff := by
  have hExact : normalizedCircle k 0 2 F=∏ _i:Fin k,(X-C (centre/2)) := by
    rw [hCluster];exact normalized_constant_factor k centre
  have hA : coeffNorm ((∏ _i:Fin k,(X-C (centre/2)))-normalizedCircle k 0 2 F) ≤
      (1/2:ℝ)^(precisionB m bEff) := by
    rw [hExact,sub_self]
    simpa only [coeffNorm_zero] using (show (0:ℝ) ≤ (1/2:ℝ)^(precisionB m bEff) by positivity)
  have h:=rescaled_children_merge m bEff k hk p F (p /ₘ F)
    O.core.inner_monic O.core.inner_degree O.core.outer_monic O.core.outer_degree
    (fun z hz=>le_of_lt (O.core.inner_roots z hz))
    (fun z hz=>le_of_lt (O.core.outer_roots z hz)) (fun _i=>centre/2) b hA hB (le_of_lt O.core.residual)
  have hTwice : (fun _i:Fin k=>2*(centre/2))=(fun _i:Fin k=>centre) := by
    funext i
    field_simp <;> ring
  simpa only [hTwice] using h

end NLARootFactorChildrenQuality
end

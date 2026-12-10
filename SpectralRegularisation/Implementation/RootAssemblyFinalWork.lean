module

public import SpectralRegularisation.Implementation.RootAssemblyProjectorSumWork
public import SpectralRegularisation.Implementation.RootAssemblyGapPackingWork
public import SpectralRegularisation.Implementation.RootAssemblyRecurrenceWork
public import SpectralRegularisation.Implementation.RootAssemblyParametersWork

@[expose] public section

section

namespace NLARootAssemblyFinal

open DeterministicSpectralRegularisation NLARootAssemblyParameters
open scoped BigOperators Matrix.Norms.L2Operator

/-- In a terminal block with at least two eigenvalues the old local cutoffs
control the complete projector sum and every internal inverse gap. This also
covers an accelerated invocation which retains the whole spectrum. -/
theorem terminal_bounds {n : ℕ} (X W : CMatrix n) (v : Fin n → ℂ)
    (Q : ℝ) (σ : Fin n → ℝ) (hQ : 0 ≤ Q) (hWX : W*X = 1)
    (hv : ∀ i, ‖v i‖ ≤ 2) (hσ : ∀ i, 0 ≤ σ i) (hσ4 : ∀ i, σ i ≤ 4)
    (hpair : ∀ i j, i ≠ j → σ i ≤ dist (v i) (v j))
    (hcut : ∀ i, ‖basisProjector X W i‖ ≤ Q*σ i) :
    (∑ i, ‖basisProjector X W i‖) ≤ 8*Q*Real.sqrt n ∧
    Function.Injective v ∧ ∀ i j, i ≠ j → 1/‖v i-v j‖ ≤ Q := by
  have pack := NLARootAssemblyGapPacking.gap_packing (n := n) le_rfl v σ hσ hσ4 hv hpair
  have hlow (i j) (hij : i ≠ j) : 1 ≤ Q*‖v i-v j‖ := by
    have h := hpair i j hij
    rw [dist_eq_norm] at h
    exact ((one_le_basisProjector_norm X W hWX i).trans (hcut i)).trans
      (mul_le_mul_of_nonneg_left h hQ)
  have hinj : Function.Injective v := by
    intro i j he
    by_contra hn
    have h := hlow i j hn
    rw [he,sub_self,norm_zero,mul_zero] at h
    norm_num at h
  refine ⟨?_,hinj,fun i j hij => (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij)))).mpr (hlow i j hij)⟩
  calc _ ≤ ∑ i, Q*σ i := Finset.sum_le_sum fun i _ => hcut i
       _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [mul_le_mul_of_nonneg_left pack.2.1 hQ]

/-- The scalar child has exactly one unit projector and no internal pairs.
No spectral gap is assigned to it. -/
theorem scalar_child (x : ℂ) :
    Matrix.diagonal (fun _ : Fin 1 => x) = (1 : CMatrix 1) * Matrix.diagonal (fun _ => x) * 1 ∧
    (∑ i : Fin 1, ‖basisProjector (1 : CMatrix 1) 1 i‖) = 1 ∧
    Function.Injective (fun _ : Fin 1 => x) := by
  have hP : basisProjector (1 : CMatrix 1) 1 0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  simp [hP,Function.Injective,Finset.univ_unique]

/-- Converts the manuscript's three local projector and gap bounds into the
all seven clauses of the frozen Challenge's CorrectOutput predicate. The hypotheses name
the intermediate dimensions and quantitative outputs from the three calls;
no assumption gives the final ratio, spectral gap, or condition number. -/
theorem correct_output_from_three_levels {N : ℕ} (hn : 2 ≤ N) (A B X W : CMatrix N)
    (v : Fin N → ℂ) (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1/2)
    (hback : ‖B-A‖ < δ) (hi : Function.Injective v) (hXW : X*W = 1) (hWX : W*X = 1)
    (hB : B = X*Matrix.diagonal v*W)
    (n₁ n₂ c₀ c₁ ct cG S₁ S₂ Q₀ Q₁ B₀ B₁ M₁ M₂ : ℝ)
    (hn₁0 : 0 ≤ n₁) (hn₂0 : 0 ≤ n₂) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hct : 0 ≤ ct) (hcG : 0 ≤ cG)
    (hn₁ : n₁ ≤ (N:ℝ) ^ (947/1000:ℝ)) (hn₂ : n₂ ≤ n₁ ^ (39/50:ℝ))
    (h₀ : (∑ i, ‖basisProjector X W i‖) ≤ c₀*(1/δ)*paperLog N δ*(N:ℝ)^(4053/2000:ℝ)*S₁)
    (hm : S₁ ≤ c₁*(64/δ)*(3*(paperLog N δ:ℝ))*n₁^(211/100:ℝ)*S₂)
    (ht : S₂ ≤ ct*(4096/δ)*Real.sqrt (3*(paperLog N δ:ℝ))*n₂^(3/2:ℝ))
    (hq₀ : Q₀ ≤ cG*(1/δ)*Real.sqrt (paperLog N δ)*(N:ℝ)^(3053/2000:ℝ))
    (hq₁ : Q₁ ≤ cG*(64/δ)*Real.sqrt (3*(paperLog N δ:ℝ))*n₁^(161/100:ℝ))
    (hb₀ : B₀ ≤ cG*(1/δ)*N) (hb₁ : B₁ ≤ cG*(64/δ)*n₁)
    (hgt : M₂ ≤ cG*(4096/δ)*Real.sqrt (3*(paperLog N δ:ℝ))*n₂)
    (hgm : M₁ ≤ max Q₁ (max (M₂/2) B₁))
    (hgr : ∀ i j, i≠j → 1/‖v i-v j‖ ≤ max Q₀ (max (M₁/2) B₀)) :
    let θ : ℝ := 563/75000
    let C₁ := 1572864*c₀*c₁*ct
    let C₂ := 8192*cG
    ‖B-A‖ < δ ∧ Function.Injective v ∧ X*W = 1 ∧ W*X = 1 ∧
    A+(B-A) = X*Matrix.diagonal v*W ∧ 0 < spectralGap (A+(B-A)) ∧
    eigenbasisConditionNumber (A+(B-A)) / spectralGap (A+(B-A)) ≤
      (C₁*C₂*(7+1/(θ/3)/Real.log 2)^3) * ((N:ℝ)/δ) ^ (20/3 : ℝ) := by
  intro θ C₁ C₂
  have hNb : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog := paper_log_bounds hn hδ hd
  have hL : (1:ℝ) ≤ paperLog N δ := by exact_mod_cast (show 1 ≤ paperLog N δ by omega)
  have mass := NLARootAssemblyRecurrence.three_level_sum hNb hn₁0 hn₂0 hL hδ hc₀ hc₁ hct hn₁ hn₂ h₀ hm ht
  have gap (i j) (hij : i≠j) := NLARootAssemblyRecurrence.three_level_gap hNb hn₁0 hn₂0 hδ hL hcG
    hn₁ hn₂ hq₀ hq₁ hb₀ hb₁ hgt hgm (hgr i j hij)
  have htrue := spectralGap_is_positive_minimum hn B X W v hWX hB hi
  have bound := NLARootAssemblyProjectorSum.ratio_from_global_bounds hn B X W v hXW hWX hB hi δ
    (paperLog N δ) C₁ C₂ hδ (by linarith) (by linarith) (by dsimp [C₁]; positivity)
    (by dsimp [C₂]; positivity) hlog.2.2.2
    (by simpa only [one_div,C₁] using mass)
    (fun i j hij => by simpa only [one_div,Real.sqrt_eq_rpow,C₂] using gap i j hij)
  change _ < _ ∧ _ ∧ _ ∧ _ ∧ A + (B-A) = _ ∧ 0 < spectralGap (A+(B-A)) ∧ _
  rw [show A + (B-A) = B by abel]
  exact ⟨hback,hi,hXW,hWX,hB,htrue.1,bound⟩

end NLARootAssemblyFinal

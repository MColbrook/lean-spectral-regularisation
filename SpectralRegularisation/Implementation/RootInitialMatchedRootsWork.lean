module

public import SpectralRegularisation.Implementation.RootInitialReferenceControllerWork
public import SpectralRegularisation.Implementation.RootOldPoleMatchedSourceWork
public import SpectralRegularisation.Implementation.LocalIterationPreciseRootMatchingWork

@[expose] public section

/-! Actual root words aligned with the initial physical SourceData.
The original H is bounded internally by the computed precision exponent.
Only proof-side root labels change; all source matrices and Gram data
remain unchanged. Distinct queries and pole avoidance are conclusions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialMatchedRoots
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAResolventTrueVectors NLARootInitialReferenceController NLARootOldPoleSeedFacts
  NLALocalIterationStoredReference NLALocalIterationRootGeometry
open scoped BigOperators

theorem matched_roots {n : ℕ} (s : MachineState) (hDimension : s.indices 0=n)
    (D : SourceData n 1 1) (hWords : SourceWords n s D) (hGeometry : Geometry s) :
    ∃ (ticks : ℕ) (out : MachineState) (D' : SourceData n 1 1),
      execute NLALocalIterationPreciseRootProgram.rootProgram ticks {s with pc:=0}=some out ∧
      Halted NLALocalIterationPreciseRootProgram.rootProgram out ∧
      NLALocalIterationCharpolyRootExecution.Result (prepared {s with pc:=0}) out ∧
      (ticks:ℝ) ≤ NLALocalIterationPreciseRootProgram.timeBudget {s with pc:=0} ∧
      SourceWords n s D' ∧ D'.B=D.B ∧ D'.H=D.H ∧ D'.γR=D.γR ∧ D'.γL=D.γL ∧
      (∀ i,‖readComplex out.memory (out.indices 96081) i.val-D'.μ i‖ ≤ D'.H⁻¹^(60*n)) ∧
      Function.Injective (fun i : Fin n=>readComplex out.memory (out.indices 96081) i.val) ∧
      (∀ (i j : Fin n),readComplex out.memory (out.indices 96081) i.val≠D'.eigenvals j) := by
  subst n
  rcases hWords with ⟨hB,hX,hW,hNodes,hQ,hS,hFPhysical,hF,hH,hRefGap⟩
  have hPhysical : D.B=currentMatrix s :=
    hB.trans (NLARootOldPoleRootGeometry.square_words (s.indices 0) (s.indices 21) s.memory).symm
  have hBase : 256*s.indices 0*s.indices 91010 ≤ 256*s.indices 0*(s.indices 91010+1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hExp := pow_le_pow_left₀ (Nat.zero_le (256*s.indices 0*s.indices 91010)) hBase 8
  have hCap : D.H ≤ (2:ℝ)^NLALocalIterationRootPrecisionProgram.exponent
      (order {s with pc:=0}) (s.indices 91010) := by
    rw [hH]
    unfold paperH NLALocalIterationRootPrecisionProgram.exponent order
    exact pow_le_pow_right₀ (by norm_num) hExp
  have hHp : 0<D.H := by linarith only [D.H_large]
  have hGeometry0 : Geometry {s with pc:=0} := {hGeometry with}
  obtain ⟨ticks,out,he,hh,hpc,hResult,hBits,hT,hClock,values,hFactor,hNorm,hNear⟩:=
    NLALocalIterationPreciseRootExecution.rootProgram_matched_correct
      {s with pc:=0} rfl hGeometry0 D.H hHp hCap
  have hFactorD : D.B.charpoly=∏ i,(X-C (values i)) := by rw [hPhysical];exact hFactor
  obtain ⟨D',hMu,hDB,hDX,hDW,hDNodes,hDQ,hDF,hDS,hDH,hGammaR,hGammaL⟩:=
    NLARootOldPoleMatchedSource.exists_aligned_source D values hFactorD
  have hWords' : SourceWords (s.indices 0) s D' := by
    unfold SourceWords
    rw [hDB,hDX,hDW,hDNodes,hDQ,hDF,hDS,hDH]
    exact ⟨hB,hX,hW,hNodes,hQ,hS,hFPhysical,hF,hH,hRefGap⟩
  let z : Fin (s.indices 0) → ℂ:=fun i=>readComplex out.memory (out.indices 96081) i.val
  have hz (i : Fin (s.indices 0)) : ‖z i-D'.μ i‖ ≤ D'.H⁻¹^(60*s.indices 0) := by
    dsimp only [z]
    rw [hMu,hDH,inv_pow]
    exact hNear i
  exact ⟨ticks,out,D',he,hh,hResult,hClock,hWords',hDB,hDH,hGammaR,hGammaL,hz,
    NLASourceDiagonalisationAccuracy.source_queries_injective D' z hz,
    NLARootOldPoleMatchedSource.matched_queries_away D' z hz⟩

end NLARootInitialMatchedRoots
end

module

public import SpectralRegularisation.Implementation.FastRationalSchemeWork
public import SpectralRegularisation.Implementation.RootLiteralInitialNormalizedAdoptionWork

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLARootLiteralInitialNormalizedAdoption

open DeterministicSpectralRegularisation NLAResolventTrueVectors NLASourceDiagonalisationAccuracy
  NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

/-- The normalized candidate already gives an exact diagonalisation after a
strict perturbation of the original input. The inverse and perturbation here
are mathematical witnesses. The machine has produced the basis and queries. -/
theorem literal_candidate_diagonalisation {q R n : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {K delta : ℝ} {A : CMatrix n} {a b c : ℕ} {reference roots raw final : MachineState}
    {D : SourceData n 1 1} {p : Parameters} {C : Choices D (queries n raw)}
    (d : InitialData scheme K n A delta a b c reference roots raw D p)
    (normalized : NLARootCandidateNormalizationBoundary.Result n raw final D (queries n raw) C)
    (same : queries n final=queries n raw) :
    let X:=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 91088) n
    let z:=queries n final
    ∃ W E : CMatrix n, ‖E‖ < delta/2 ∧ Function.Injective z ∧
      X*W=1 ∧ W*X=1 ∧ A+E=X*Matrix.diagonal z*W ∧ 0<spectralGap (A+E) ∧
      Real.sqrt (frobeniusSquared (A+E-D.B)) ≤ eta p ∧ ‖W‖ ≤ 2*D.H^(32*n) := by
  have pd : p.delta=delta := d.parameters.2.2.2.1
  have tiny := NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta
    (by have:=p.order;omega) p.level_positive p.delta_positive.le
  change eta p ≤ p.delta/(2:ℝ)^30 at tiny
  have h1 : eta p ≤ 1 := by norm_num at tiny;linarith [p.delta_half]
  have h0 : 0 ≤ eta p := by
    unfold eta
    exact div_nonneg p.delta_positive.le (by positivity)
  obtain ⟨W,correction,hXW,hWX,hW,_,hF,hB,_⟩:=
    source_explicit_accuracy_correction C (eta p) h0 h1 d.strong_accuracy
  let E:=(D.B-A)+correction
  have original : A+E=D.B+correction := by dsimp only [E];abel
  have bound : ‖E‖ < delta/2 := by
    have tr:=norm_add_le (D.B-A) correction
    have hc:=(operatorNorm_le_frobeniusSqrt correction).trans hF
    change ‖D.B-A+correction‖ < delta/2
    rw [pd] at tiny
    norm_num at tiny
    linarith [d.error,p.delta_positive]
  have injective := source_queries_injective D (queries n raw) d.accuracy
  have gap := (spectralGap_is_positive_minimum D.dimension (D.B+correction)
    (candidateBasis C) W (queries n raw) hWX hB injective).1
  dsimp only
  rw [same,normalized.basis]
  refine ⟨W,E,bound,injective,hXW,hWX,original.trans hB,original.symm ▸ gap,?_,hW⟩
  rw [original,show D.B+correction-D.B=correction by abel]
  exact hF

/-- For all original inputs, one fixed machine returns physical arrays for
the basis and distinct eigenvalues of a nearby matrix. The return addresses
here are the intermediate normalization addresses. -/
theorem exists_literal_candidate_diagonalisation_of_scheme {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) :
    ∃ code : Program, ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
      2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
      ∃ ticks final, execute code ticks (initialState n A delta)=some final ∧ Halted code final ∧
        let X:=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 91088) n
        let z:=queries n final
        ∃ W E : CMatrix n, ‖E‖ < delta/2 ∧ Function.Injective z ∧
          X*W=1 ∧ W*X=1 ∧ A+E=X*Matrix.diagonal z*W ∧ 0<spectralGap (A+E) := by
  obtain ⟨_,code,_,_,allInputs⟩:=exists_verified_literal_initial_normalized_adoption_candidates scheme hq
  refine ⟨code,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,b,c,t,reference,roots,raw,final,D,p,C,_,_,data,execution,halt,_,normalized,same⟩:=
    allInputs n A delta hn hd hHalf hA
  obtain ⟨W,E,size,inj,hXW,hWX,diag,gap,_,_⟩:=literal_candidate_diagonalisation data normalized same
  exact ⟨_,final,execution,halt,W,E,size,inj,hXW,hWX,diag,gap⟩

/-- One fixed machine works for every admissible original matrix and tolerance.
The finite rational multiplication scheme is fixed before the input. -/
theorem exists_literal_candidate_diagonalisation :
    ∃ code : Program, ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
      2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
      ∃ ticks final, execute code ticks (initialState n A delta)=some final ∧ Halted code final ∧
        let X:=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 91088) n
        let z:=queries n final
        ∃ W E : CMatrix n, ‖E‖ < delta/2 ∧ Function.Injective z ∧
          X*W=1 ∧ W*X=1 ∧ A+E=X*Matrix.diagonal z*W ∧ 0<spectralGap (A+E) := by
  obtain ⟨q,R,hq,_,_,⟨scheme⟩⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  exact exists_literal_candidate_diagonalisation_of_scheme scheme hq

end NLARootLiteralInitialNormalizedAdoption
end

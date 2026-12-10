module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationBoundaryWork
public import SpectralRegularisation.Implementation.RootLiteralInitialAdoptionCandidateGuardsWork

@[expose] public section

/-! Full retained output of the literal-input root/candidate producer, plus
memory-transfer facts for its actual normalization caller. Every source,
accuracy and physical-vector certificate is an output of the original code.
No field is an additional input premise of the literal existence endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialNormalizedAdoption
open DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLARootLiteralInitialRoots NLARootLiteralInitialReference NLARootInitialReferenceController
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootLocalStagePotential
  NLASourceDiagonalisationAccuracy
open scoped BigOperators Matrix.Norms.L2Operator

def queries (n : ℕ) (s : MachineState) (i : Fin n) : ℂ :=
  NLAPolynomialDegree.readComplex s.memory (s.indices 115022) i.val

structure InitialData {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (K : ℝ) (n : ℕ) (A : CMatrix n) (delta : ℝ) (a b c : ℕ)
    (reference roots raw : MachineState) (D : SourceData n 1 1) (p : Parameters) : Prop where
  history : InitialHistory n q R A delta reference
  words : SourceWords n roots D
  spans : Spans n roots
  parameters : NLARootInitialParameters.Words n delta roots p
  largest : NLARootInitialParameters.Largest p
  original_H : D.H=H p
  true_norm : ∀ i : Fin n,‖D.μ i‖ ≤ 2
  strong_accuracy : ∀ i : Fin n,‖queries n raw i-D.μ i‖ ≤ eta p*(D.H⁻¹)^(100*n)
  bits : roots.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L
  candidates : NLALocalIterationCandidateData.Result scheme n 1 1
    (roots.indices 15) (roots.indices 17) (roots.indices 16) (roots.indices 17)
    (roots.indices 96081) (roots.indices 19) (roots.indices 20) (roots.indices 31)
    {published roots with pc:=0} raw
  current_B : NLAMatrixMemoryRefinement.readMatrix raw.memory (raw.indices 115021) n=D.B
  cache : ∀ d i,(d,i)∈cacheMap → raw.indices d=roots.indices i
  accuracy : ∀ i : Fin n,‖queries n raw i-D.μ i‖ ≤ D.H⁻¹^(60*n)
  away : ∀ i j : Fin n,queries n raw i≠D.eigenvals j
  error : ‖D.B-A‖ < delta/3
  discriminant : 8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖
  initial_clock : (a:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12
  root_clock : (b:ℝ) ≤ NLARootAdoptionRoot.timeBudget {reference with pc:=0}
  candidate_clock : c ≤ NLALocalIterationCandidateProgram.clock q R n 1 1
    (roots.indices 17) (roots.indices 96081) (roots.indices 31)+26
  right_words : ∀ i j : Fin n,
    NLAPolynomialDegree.readComplex raw.memory (raw.indices 15) (i.val*n+j.val)=
      sourceRight D (queries n raw j) 0 i 0
  left_words : ∀ i j : Fin n,
    NLAPolynomialDegree.readComplex raw.memory (raw.indices 16) (i.val*n+j.val)=
      sourceLeft D (queries n raw i) 0 0 j
  pairing_nonzero : ∀ j : Fin n,(∑ i : Fin n,
    NLAPolynomialDegree.readComplex raw.memory (raw.indices 16) (j.val*n+i.val)*
    NLAPolynomialDegree.readComplex raw.memory (raw.indices 15) (i.val*n+j.val))≠0
  positive_squares : ∀ j : Fin n,
    0 < (∑ i : Fin n,Complex.normSq
      (NLAPolynomialDegree.readComplex raw.memory (raw.indices 15) (i.val*n+j.val))) ∧
    0 < (∑ i : Fin n,Complex.normSq
      (NLAPolynomialDegree.readComplex raw.memory (raw.indices 16) (j.val*n+i.val))) ∧
    0 < Complex.normSq (∑ i : Fin n,
      NLAPolynomialDegree.readComplex raw.memory (raw.indices 16) (j.val*n+i.val)*
      NLAPolynomialDegree.readComplex raw.memory (raw.indices 15) (i.val*n+j.val))

theorem candidate_frontier_ge (n r s S B : ℕ) :
    B ≤ NLALocalIterationCandidateProgram.compactFrontier n r s S B := by
  have hCF : B ≤ NLALocalIterationCandidateProgram.cofactorEnd n r s S B :=
    ((NLAFFTClientResolventCofactorPairGeometry.base_le_adjointEnd n s S B).trans
      (NLAFFTClientResolventCofactorPairGeometry.adjointEnd_le_rightEnd 32 n r s n S B)).trans
      (NLAFFTClientResolventCofactorPairGeometry.rightEnd_le_finalEnd 32 n r s n S B)
  obtain ⟨_,_,_,_,_,_,hF⟩:=NLAFFTClientStoredCandidateGeometry.persistent_bounds n r s
    (NLALocalIterationCandidateProgram.cofactorEnd n r s S B)
  exact hCF.trans hF

theorem InitialData.query_live {q R : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {K : ℝ} {n : ℕ} {A : CMatrix n} {delta : ℝ} {a b c : ℕ}
    {reference roots raw : MachineState} {D : SourceData n 1 1} {p : Parameters}
    (h : InitialData scheme K n A delta a b c reference roots raw D p) :
    raw.indices 115022+2*n ≤ raw.indices 31 := by
  rw [h.cache 115022 96081 (by simp [cacheMap]),h.candidates.frontier]
  exact (le_of_eq h.spans.2.2.2.2.2.2).trans
    (candidate_frontier_ge n 1 1 (roots.indices 17) (roots.indices 31))

theorem normalization_output_pc {n : ℕ} {initial final : MachineState}
    {D : SourceData n 1 1} {z : Fin n → ℂ} {C : Choices D z}
    (h : NLARootCandidateNormalizationBoundary.Result n initial final D z C) (pc : ℕ) :
    NLARootCandidateNormalizationBoundary.Result n initial {final with pc:=pc} D z C :=
  ⟨h.dimension,h.right_rank,h.left_rank,h.bits,h.old_x_pointer,h.old_y_pointer,
    h.right_pointer,h.auxiliary_pointer,h.factor_pointer,h.end_pointer,h.frontier,
    h.basis,h.estimate,h.factor_positive,h.column_window,h.metadata,h.indices,h.reals,h.memory⟩

theorem normalization_input_pc_forget {n : ℕ} {initial final : MachineState}
    {D : SourceData n 1 1} {z : Fin n → ℂ} {C : Choices D z} (pc : ℕ)
    (h : NLARootCandidateNormalizationBoundary.Result n {initial with pc:=pc} final D z C) :
    NLARootCandidateNormalizationBoundary.Result n initial final D z C :=
  ⟨h.dimension,h.right_rank,h.left_rank,h.bits,h.old_x_pointer,h.old_y_pointer,
    h.right_pointer,h.auxiliary_pointer,h.factor_pointer,h.end_pointer,h.frontier,
    h.basis,h.estimate,h.factor_positive,h.column_window,h.metadata,h.indices,h.reals,h.memory⟩

end NLARootLiteralInitialNormalizedAdoption
end

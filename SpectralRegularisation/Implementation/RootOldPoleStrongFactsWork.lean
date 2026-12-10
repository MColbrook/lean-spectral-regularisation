module

public import SpectralRegularisation.Implementation.RootOldPoleSeedFactsWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedStrongWork

@[expose] public section

/-! Construct every initial-reference seed fact from the actual strong
normalized-seed certificate and original input domain. No source matrix,
gap, basis norm, dyadic cover or successful execution is assumed afresh.
The static dimension is the original input dimension throughout. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleStrongFacts
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement
  NLARootOldPoleSeedFacts NLARootOldPoleInitialBounds
open scoped Matrix.Norms.L2Operator

theorem strong_seed_facts {raw seed final : MachineState}
    (h : NLARootSeedNormalizedStrong.Certificate raw seed final)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 < 1/2)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix raw‖ ≤ 1) :
    SeedFacts (raw.indices 0) final (NLARootSeedInitializedMachine.inputMatrix raw)
      (NLASeedOriginalCompleteCertificate.physicalMatrix raw seed 91084)
      (NLASeedOriginalCompleteCertificate.physicalMatrix raw seed 91085) := by
  have c:=h.normalized.original
  have hu1 : raw.registers 89 ≤ 1 := by linarith only [hu]
  have hCover:=NLASeedOriginalCompleteMath.actual_level_cover raw
  have hCoverFinal : 64*(raw.indices 0:ℝ)/raw.registers 89 ≤ (2:ℝ)^(final.indices 91010) := by
    rw [c.level]
    exact hCover
  have hLevel:=level_positive (raw.indices 0) (final.indices 91010) (raw.registers 89)
    hn hd hu1 hCoverFinal
  have hProduct : NLARootSeedNormalizedStrong.rawProduct seed=
      ‖NLASeedOriginalCompleteCertificate.physicalMatrix raw seed 91084‖*
        ‖NLASeedOriginalCompleteCertificate.physicalMatrix raw seed 91085‖ := by
    unfold NLARootSeedNormalizedStrong.rawProduct NLARootSeedColumnNormalization.sourceX
      NLARootSeedColumnNormalization.sourceY NLASeedOriginalCompleteCertificate.physicalMatrix
    rw [h.seed_certificate.dimension]
  have hRaw:=h.raw_condition
  rw [hProduct] at hRaw
  unfold NLARootSeedNormalizedStrong.rawCap at hRaw
  have hRight:=h.right_bound
  unfold NLARootSeedNormalizedCertificate.matrix at hRight
  rw [c.dimension] at hRight
  have hDual:=h.dual_bound
  unfold NLARootSeedNormalizedCertificate.matrix at hDual
  rw [c.dimension,hProduct] at hDual
  have hInv:=h.normalized.normalized_inverse
  unfold NLARootSeedNormalizedCertificate.matrix at hInv
  rw [c.dimension] at hInv
  have hDiag:=h.normalized.normalized_diagonalization
  unfold NLARootSeedNormalizedCertificate.matrix NLARootSeedNormalizedCertificate.nodes at hDiag
  rw [c.dimension] at hDiag
  have hIndividual:=h.normalized.normalized_individual
  unfold NLARootSeedNormalizedCertificate.matrix at hIndividual
  rw [c.dimension] at hIndividual
  have hH : NLASeedOriginalCompleteCertificate.paperH raw=paperH (raw.indices 0) final := by
    unfold NLASeedOriginalCompleteCertificate.paperH paperH
    rw [c.level]
  rw [hH] at hIndividual
  have hNodes : nodes (raw.indices 0) final=NLASeedOriginalCompleteCertificate.nodeValue raw final := by
    funext i
    rfl
  have hBSpan:=c.matrix_spans 91086 (by decide)
  rw [c.dimension] at hBSpan
  have hXSpan:=h.normalized.normalized_spans 91088 (by decide)
  rw [c.dimension] at hXSpan
  have hYSpan:=h.normalized.normalized_spans 91089 (by decide)
  rw [c.dimension] at hYSpan
  have hNodesSpan:=c.nodes_span
  rw [c.dimension] at hNodesSpan
  refine {
    order:=hn
    dimension:=c.dimension
    delta_positive:=?_
    delta_half:=?_
    level_positive:=hLevel
    cover:=?_
    input_norm:=hA
    b_span:=hBSpan
    x_span:=hXSpan
    y_span:=hYSpan
    nodes_span:=hNodesSpan
    error:=?_
    inverse:=hInv
    diagonalization:=hDiag
    node_gap:=?_
    node_norm:=?_
    raw_condition:=?_
    right_bound:=hRight
    dual_bound:=hDual
    individual:=hIndividual }
  · rw [c.saved_delta];exact hd
  · rw [c.saved_delta];exact hu
  · rw [c.saved_delta];exact hCoverFinal
  · rw [c.saved_delta];exact c.error
  · rw [c.saved_delta,hNodes];exact c.node_gap
  · rw [hNodes];exact c.node_norm
  · rw [c.saved_delta];exact hRaw

end NLARootOldPoleStrongFacts
end

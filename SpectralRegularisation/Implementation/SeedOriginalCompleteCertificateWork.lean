module

public import SpectralRegularisation.Implementation.SeedOriginalCompletePrefixWork
public import SpectralRegularisation.Implementation.SeedOriginalCompleteMathWork

@[expose] public section

/-! Clean interface for the physical initialized seed certificate.
Only the two internally produced stage results and the raw paper domain
are premises. This conditional bridge is consumed inside full execution. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalCompleteCertificate
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAComplexSelectionMemory
open NLASeedOriginalCompleteDimensions NLASeedOriginalCompletePrefix
open scoped BigOperators Matrix.Norms.L2Operator

def paperH (raw : MachineState) : ℝ :=
  (2:ℝ)^((256*raw.indices 0*NLARootSeedRealPrecisionExecution.countLevel raw)^8)

def physicalMatrix (raw final : MachineState) (pointer : ℕ) : CMatrix (raw.indices 0) :=
  readMatrix final.memory (final.indices pointer) (raw.indices 0)

def nodeValue (raw final : MachineState) : Fin (raw.indices 0) → ℂ :=
  fun i=>word final.memory (final.indices 91081) i.val

structure Certificate (raw final : MachineState) : Prop where
  dimension : final.indices 0=raw.indices 0
  cached_dimension : final.indices 91000=raw.indices 0
  level : final.indices 91010=NLARootSeedRealPrecisionExecution.countLevel raw
  precision : final.indices 4500=NLARootSeedRootJitterProgram.precisionBits raw
  saved_delta : final.registers 90000=raw.registers 89
  matrix_spans : ∀ pointer,pointer=91082 ∨ pointer=91083 ∨ pointer=91084 ∨ pointer=91085 ∨ pointer=91086 →
    final.indices pointer+2*(final.indices 0*final.indices 0) ≤ final.indices 31
  nodes_span : final.indices 91081+2*final.indices 0 ≤ final.indices 31
  inverse : physicalMatrix raw final 91084*physicalMatrix raw final 91085=1 ∧
    physicalMatrix raw final 91085*physicalMatrix raw final 91084=1
  diagonalization : physicalMatrix raw final 91086=
    physicalMatrix raw final 91084*Matrix.diagonal (nodeValue raw final)*physicalMatrix raw final 91085
  error : ‖physicalMatrix raw final 91086-NLARootSeedInitializedMachine.inputMatrix raw‖ < raw.registers 89/4
  norm : ‖physicalMatrix raw final 91086‖ ≤ 2
  simple : (physicalMatrix raw final 91086).charpoly.Separable
  positive_gap : 0 < spectralGap (physicalMatrix raw final 91086)
  gap : raw.registers 89/(8*(raw.indices 0:ℝ)) ≤ spectralGap (physicalMatrix raw final 91086)
  node_gap : ∀ i j : Fin (raw.indices 0),i≠j →
    raw.registers 89/(8*(raw.indices 0:ℝ)) ≤ ‖nodeValue raw final i-nodeValue raw final j‖
  node_norm : ∀ i : Fin (raw.indices 0),‖nodeValue raw final i‖ ≤ 2
  inverse_node_gap : ∀ i j : Fin (raw.indices 0),i≠j →
    ‖nodeValue raw final i-nodeValue raw final j‖⁻¹ ≤ paperH raw
  condition : ‖physicalMatrix raw final 91084‖*‖physicalMatrix raw final 91085‖ ≤ paperH raw
  raw_condition : ‖physicalMatrix raw final 91084‖*‖physicalMatrix raw final 91085‖ ≤
    (51/50:ℝ)*NLARootSeedTriangularSubstitutionBounds.scale (raw.indices 0) 4
      (raw.registers 89/(8*(raw.indices 0:ℝ)))^(4*raw.indices 0+1)
  individual_norms : ‖physicalMatrix raw final 91084‖ ≤ paperH raw ∧
    ‖physicalMatrix raw final 91085‖ ≤ paperH raw
  basis_condition : eigenbasisConditionNumber (physicalMatrix raw final 91086) ≤ paperH raw
  envelope : (100:ℝ) ≤ paperH raw ∧ (raw.indices 0:ℝ)^4 ≤ paperH raw

theorem complete_certificate {q R iq iR : ℕ} {raw coefficient boundary final : MachineState}
    (hPrefix : NLARootSeedPrefixJitter.Result q R raw coefficient boundary)
    (hSuffix : NLASeedOriginalSuffix.Result iq iR boundary final)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix raw‖ ≤ 1) :
    Certificate raw final := by
  have hp:=NLARootSeedPrefixProperties.actual_parameters hPrefix
  have hSpans : boundary.indices 91080+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91081+2*boundary.indices 0 ≤ boundary.indices 31 ∧
      boundary.indices 18+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 17+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91063+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 ∧
      boundary.indices 91064+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31 := by
    rw [hp.1]
    exact ⟨hPrefix.shifted_span,hPrefix.values_span,hPrefix.spans.2.2.1,hPrefix.spans.2.1,
      hPrefix.u_span,hPrefix.w_span⟩
  have hs0:=suffix_facts hSuffix hSpans.1 hSpans.2.1 hSpans.2.2.1 hSpans.2.2.2.1
    hSpans.2.2.2.2.1 hSpans.2.2.2.2.2
  have hs:=SuffixFacts.resize (boundary.indices 0) (raw.indices 0) hp.1 boundary final hs0
  have hf:=prefix_facts hPrefix hn
  have hValues : ∀ i,value (raw.indices 0) final i=mat (raw.indices 0) boundary 91080 i i := by
    rw [hs.values]
    exact hf.diagonal
  have hPair : ∀ i j : Fin (raw.indices 0),i≠j →
      raw.registers 89/(8*(raw.indices 0:ℝ)) ≤ ‖value (raw.indices 0) final i-value (raw.indices 0) final j‖ := by
    rw [hs.values]
    exact hf.gap
  have hRec : ∀ i j : Fin (raw.indices 0),i < j →
      (value (raw.indices 0) final j-mat (raw.indices 0) boundary 91080 i i)*mat (raw.indices 0) final 91082 i j=
      ∑ k : Fin (raw.indices 0),if i < k then
        mat (raw.indices 0) boundary 91080 i k*mat (raw.indices 0) final 91082 k j else 0 := by
    rw [hs.values]
    exact hs.recurrence
  have hCover:=NLASeedOriginalCompleteMath.actual_level_cover raw
  have hPure:=NLARootSeedOriginalCertificate.seed_certificate hn
    (NLARootSeedRealPrecisionExecution.countLevel raw) (raw.registers 89) hd hu hCover
    (NLARootSeedInitializedMachine.inputMatrix raw)
    (mat (raw.indices 0) boundary 16) (mat (raw.indices 0) boundary 34)
    (mat (raw.indices 0) boundary 18) (mat (raw.indices 0) boundary 17)
    (mat (raw.indices 0) boundary 91063) (mat (raw.indices 0) boundary 91064)
    (mat (raw.indices 0) boundary 91065) (mat (raw.indices 0) boundary 91080)
    (mat (raw.indices 0) final 91082) (mat (raw.indices 0) final 91083)
    (value (raw.indices 0) final)
    hA hf.rl hf.lr hf.uw hf.wu hf.norm_r hf.norm_l hf.norm_u hf.norm_w
    hf.row hf.base_error hf.row_error hf.shift_error hf.shifted_norm hf.shifted_upper
    hs.upper hs.one hs.inverse.1 hValues hPair hRec
  dsimp only at hPure
  simp only [←hs.x,←hs.y,←hs.b] at hPure
  obtain ⟨hXY,hYX,hDiag,hError,hNorm,hSimple,hPositive,hGap,hCondition,hBasis⟩:=hPure
  have hIndividual:=NLASeedOriginalCompleteMath.individual_bounds hn
    (NLARootSeedRealPrecisionExecution.countLevel raw) (raw.registers 89) hd hu hCover
    (mat (raw.indices 0) boundary 18) (mat (raw.indices 0) boundary 17)
    (mat (raw.indices 0) boundary 91063) (mat (raw.indices 0) boundary 91064)
    (mat (raw.indices 0) boundary 91080) (mat (raw.indices 0) final 91082) (mat (raw.indices 0) final 91083)
    (value (raw.indices 0) final) hf.norm_r hf.norm_l hf.norm_u hf.norm_w hf.shifted_norm
    hs.upper hs.one hs.inverse.1 hValues hPair hRec
  simp only [←hs.x,←hs.y] at hIndividual
  have hRawCondition:=NLASeedOriginalCompleteMath.raw_condition_bound hn (raw.registers 89) hd
    (mat (raw.indices 0) boundary 18) (mat (raw.indices 0) boundary 17)
    (mat (raw.indices 0) boundary 91063) (mat (raw.indices 0) boundary 91064)
    (mat (raw.indices 0) boundary 91080) (mat (raw.indices 0) final 91082) (mat (raw.indices 0) final 91083)
    (value (raw.indices 0) final) hf.norm_r hf.norm_l hf.norm_u hf.norm_w hf.shifted_norm
    hs.upper hs.one hs.inverse.1 hValues hPair hRec
  simp only [←hs.x,←hs.y] at hRawCondition
  have hEnvelope:=NLARootSeedInitialEnvelope.dyadic_envelope (raw.indices 0)
    (NLARootSeedRealPrecisionExecution.countLevel raw) (raw.registers 89) hn hd hu hCover
  have hInverseGap:=NLARootSeedInitialEnvelope.inverse_gap (raw.indices 0)
    (NLARootSeedRealPrecisionExecution.countLevel raw) (raw.registers 89) hn hd hu hCover
    (value (raw.indices 0) final) hPair
  have hNodeNorm:=NLASeedOriginalCompleteMath.nodes_norm
    (mat (raw.indices 0) final 91086) (mat (raw.indices 0) final 91084) (mat (raw.indices 0) final 91085)
    (value (raw.indices 0) final) hYX hDiag hNorm
  refine {
    dimension:=hSuffix.dimension.trans hp.1
    cached_dimension:=?_
    level:=?_
    precision:=hSuffix.bits.trans hp.2.2.2.2
    saved_delta:=(hSuffix.real_frame 90000 (by decide)).trans hp.2.2.1
    matrix_spans:=?_
    nodes_span:=?_
    inverse:=⟨hXY,hYX⟩
    diagonalization:=hDiag
    error:=hError
    norm:=hNorm
    simple:=hSimple
    positive_gap:=hPositive
    gap:=hGap
    node_gap:=hPair
    node_norm:=hNodeNorm
    inverse_node_gap:=hInverseGap
    condition:=hCondition
    raw_condition:=hRawCondition
    individual_norms:=hIndividual
    basis_condition:=hBasis
    envelope:=⟨hEnvelope.1,hEnvelope.2.1⟩ }
  · exact (hSuffix.high_indices 91000 (by decide) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.2.1
  · exact (hSuffix.high_indices 91010 (by decide) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp.2.2.2.1
  · intro pointer hPointer
    rcases hPointer with rfl|rfl|rfl|rfl|rfl
    · exact hSuffix.basis_and_inverse_spans.1
    · exact hSuffix.basis_and_inverse_spans.2
    · exact hSuffix.product_spans.1 91084 (Or.inl rfl)
    · exact hSuffix.product_spans.1 91085 (Or.inr (Or.inl rfl))
    · exact hSuffix.product_spans.1 91086 (Or.inr (Or.inr rfl))
  · rw [hSuffix.dimension,hp.1,hSuffix.high_indices 91081 (by decide) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hPrefix.values_span.trans hSuffix.frontier_mono

end NLASeedOriginalCompleteCertificate
end

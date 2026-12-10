module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeWordsWork

@[expose] public section

/-! Current-word meanings of both ordinary direction products after all
later allocations. The dual row is q-transpose times Y, without conjugation.
Original X/Y spans suffice; no matrix inverse or product oracle is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeDirectionsMeaning
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement Matrix
  NLARootOldPoleInitialRuntimePipeline NLARootOldPoleInitialRuntimeFrames
  NLARootOldPoleInitialRuntimeWords
open scoped Matrix

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem direction_spans (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    direction.indices 91094+2*initial.indices 0 ≤ direction.indices 31 ∧
      direction.indices 91095+2*initial.indices 0 ≤ direction.indices 31 := by
  constructor
  · rw [h.direction_result.u_pointer,h.direction_result.frontier,h.direction_result.end_pointer]
    change core.indices 31+2*(core.indices 0*core.indices 0)+2*initial.indices 0 ≤
      core.indices 31+2*(core.indices 0*core.indices 0)+4*core.indices 0
    rw [h.core_dimension]
    omega
  · rw [h.direction_result.row_pointer,h.direction_result.frontier,h.direction_result.end_pointer]
    change core.indices 31+2*(core.indices 0*core.indices 0)+2*core.indices 0+2*initial.indices 0 ≤
      core.indices 31+2*(core.indices 0*core.indices 0)+4*core.indices 0
    rw [h.core_dimension]
    omega

theorem retained_direction_vectors (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91094)=
      NLAIndividualMatrixVector.readVector (initial.indices 0) direction.memory (direction.indices 91094) ∧
    NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91095)=
      NLAIndividualMatrixVector.readVector (initial.indices 0) direction.memory (direction.indices 91095) := by
  constructor
  · rw [post_direction_index h 91094 (by decide) (by left;decide) (by left;decide)]
    exact NLARootOldPoleDirectionProductsGeometry.vector_prefix _ _ _ direction.memory updated.memory
      (direction_spans h).1 (post_direction_prefix h)
  · rw [post_direction_index h 91095 (by decide) (by left;decide) (by left;decide)]
    exact NLARootOldPoleDirectionProductsGeometry.vector_prefix _ _ _ direction.memory updated.memory
      (direction_spans h).2 (post_direction_prefix h)

theorem retained_flat_vector (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91092)=
      NLAIndividualMatrixVector.readVector (initial.indices 0) core.memory (core.indices 91092) := by
  have hSpan:core.indices 91092+2*initial.indices 0 ≤ core.indices 31:=by
    rw [h.core_eq,NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 91092
      (by decide) (by decide) (by decide) (by decide) (by decide),
      (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.1,
      h.flat_result.q_pointer,h.flat_result.frontier,h.flat_result.end_pointer]
    change scalar.indices 31+2*scalar.indices 0+2*initial.indices 0 ≤ scalar.indices 31+4*scalar.indices 0+2
    rw [h.scalar_dimension]
    omega
  rw [post_core_index h 91092 (by decide) (by left;decide) (by decide) (by decide) (by decide)
    (by left;decide) (by left;decide)]
  exact NLARootOldPoleDirectionProductsGeometry.vector_prefix _ _ _ core.memory updated.memory hSpan (post_core_prefix h)

theorem direction_products (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91094)=
      readMatrix initial.memory (initial.indices 91088) (initial.indices 0) *ᵥ
        NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91092) ∧
    NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91095)=
      NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91092) ᵥ*
        readMatrix initial.memory (initial.indices 91089) (initial.indices 0) := by
  have hu:=h.direction_result.u_words
  have hr:=h.direction_result.row_words
  dsimp only [NLARootOldPoleDirectionProducts.sourceX,NLARootOldPoleDirectionProducts.sourceY,
    NLARootOldPoleDirectionProducts.sourceQ] at hu hr
  rw [h.core_dimension] at hu hr
  have huFinal: NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91094)=
      readMatrix core.memory (core.indices 91088) (initial.indices 0) *ᵥ
        NLAIndividualMatrixVector.readVector (initial.indices 0) core.memory (core.indices 91092):=
    (retained_direction_vectors h).1.trans hu
  have hrFinal: NLAIndividualMatrixVector.readVector (initial.indices 0) updated.memory (updated.indices 91095)=
      NLAIndividualMatrixVector.readVector (initial.indices 0) core.memory (core.indices 91092) ᵥ*
        readMatrix core.memory (core.indices 91089) (initial.indices 0):=
    (retained_direction_vectors h).2.trans hr
  rw [core_matrix h 91088 (by unfold NLARootOldPoleInitialRuntimeState.StableIndex;decide) hX,←retained_flat_vector h] at huFinal
  rw [core_matrix h 91089 (by unfold NLARootOldPoleInitialRuntimeState.StableIndex;decide) hY,←retained_flat_vector h] at hrFinal
  exact ⟨huFinal,hrFinal⟩

end NLARootOldPoleInitialRuntimeDirectionsMeaning
end

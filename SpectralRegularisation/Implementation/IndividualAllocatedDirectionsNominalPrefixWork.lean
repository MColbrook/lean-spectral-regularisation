module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsSignPrefixWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsNominalTailWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsThresholdWork

@[expose] public section

/-! Actual first seventeen kernels: prepared ordinary signs, both packed
nominal directions, the ordinary Y transpose and exact positive theta. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement
  NLAIndividualMatrixVector NLAIndividualPhysicalSigns NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
open scoped BigOperators Matrix.Norms.L2Operator

def nominalPrefixSources : List Program := NLAIndividualAllocatedDirectionsProgram.sources.take 17

theorem nominal_prefix (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31)
    (hYX : inputY initial*inputX initial=1) (hWeights : ∀ i,0 ≤ inputWeights initial i) :
    ∃ (ticks : ℕ) (final : MachineState) (k : ℕ) (logical : MachineState),
      ChainExecution nominalPrefixSources initial ticks final ∧ ticks ≤ 6000*(initial.indices 0+1)^2 ∧
      Persistent initial final ∧
      ComputedSignDirections true (inputWeights initial)
        (fun j i=>inputY initial i j) (fun j i=>inputX initial j i) logical.memory k ∧
      (2^k)^2 < 4*initial.indices 0 ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 0)=
        (fun i=>storedOutputDirection (initial.indices 0) logical.memory
          (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 1)=
        (fun i=>storedOutputDirection (initial.indices 0) logical.memory
          (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0) i) ∧
      ‖euclidean (readVector (initial.indices 0) final.memory (vectorBase initial 0))‖ ≤ 1/2 ∧
      ‖euclidean (readVector (initial.indices 0) final.memory (vectorBase initial 1))‖ ≤ 1/2 ∧
      readMatrix final.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose ∧
      readMatrix final.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose ∧
      final.registers 190=threshold (inputX initial) (inputY initial) ∧ final.registers 191=1 := by
  obtain ⟨ts,signed,k,logical,hTS,hCS,hSigned,hRel,hComputed,hScale,hNormU,hNormV,hXT⟩:=
    sign_prefix initial hn hX hY hW hYX hWeights
  obtain ⟨tp,packed,hTP,hCP,hPacked,hU,hV,hYT,hXTKeep⟩:=nominal_tail hSigned hn hY hRel
  have hXTPacked : readMatrix packed.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose :=
    hXTKeep.trans hXT
  obtain ⟨final,hTTheta,hFinal,hTheta,hSigma,hPositive,hMemory⟩:=threshold_stage hPacked hn
  have hUFinal : readVector (initial.indices 0) final.memory (vectorBase initial 0)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) := by
    simpa only [hMemory] using hU
  have hVFinal : readVector (initial.indices 0) final.memory (vectorBase initial 1)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0) i) := by
    simpa only [hMemory] using hV
  have hXTFinal : readMatrix final.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose := by
    simpa only [hMemory] using hXTPacked
  have hYTFinal : readMatrix final.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose := by
    simpa only [hMemory,inputY] using hYT
  have hThetaFinal : final.registers 190=threshold (inputX initial) (inputY initial) := by
    rw [hPacked.input_matrix 110001 (by simp) hX,hPacked.input_matrix 110002 (by simp) hY] at hTheta
    exact hTheta
  have hJoinedPacked:=NLARootSeedTriangularJoin.chain_append hTS _ packed _ hTP
  have hJoined:=NLARootSeedTriangularJoin.chain_append hJoinedPacked _ final _ hTTheta
  refine ⟨ts+tp+(20*(initial.indices 0)^2+21),final,k,logical,?_,?_,hFinal,hComputed,hScale,
    hUFinal,hVFinal,?_,?_,hXTFinal,hYTFinal,hThetaFinal,hSigma⟩
  · simpa only [nominalPrefixSources,signPrefixSources,packingSources,
      NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc] using hJoined
  · nlinarith only [hCS,hCP,Nat.zero_le (initial.indices 0),Nat.zero_le (initial.indices 0*initial.indices 0)]
  · rw [euclidean_logical _ _ _ _ hUFinal]
    exact hNormU
  · rw [euclidean_logical _ _ _ _ hVFinal]
    exact hNormV

end NLAIndividualAllocatedDirectionsExecution
end

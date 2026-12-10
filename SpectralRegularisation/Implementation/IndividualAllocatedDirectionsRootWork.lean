module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsNominalPrefixWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateTailWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsRestoreWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMathCertificateWork

@[expose] public section

/-! Complete charged execution from ordinary X/Y/weight words. Every
intermediate sign witness, array, product and floor is constructed by code. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirections
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualAllocatedDirectionsExecution

structure Result (initial final : MachineState) (k : ℕ) : Prop where
  persistent : Persistent initial final
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=memoryEnd initial
  theta : final.registers 190=threshold (inputX initial) (inputY initial)
  certificate : NLAIndividualAllocatedDirectionsMath.Certificate (initial.indices 0)
    (inputX initial) (inputY initial) (inputWeights initial)
    (readVector (initial.indices 0) final.memory (vectorBase initial 0))
    (readVector (initial.indices 0) final.memory (vectorBase initial 1))
    (readVector (initial.indices 0) final.memory (vectorBase initial 4))
    (readVector (initial.indices 0) final.memory (vectorBase initial 5)) k
  left_coordinates : readVector (initial.indices 0) final.memory (vectorBase initial 2)=
    inputY initial *ᵥ readVector (initial.indices 0) final.memory (vectorBase initial 4)
  right_coordinates : readVector (initial.indices 0) final.memory (vectorBase initial 3)=
    readVector (initial.indices 0) final.memory (vectorBase initial 5) ᵥ* inputX initial

theorem full_chain (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31)
    (hXY : inputX initial*inputY initial=1) (hYX : inputY initial*inputX initial=1)
    (hWeights : ∀ i,0 ≤ inputWeights initial i) :
    ∃ (ticks : ℕ) (final : MachineState) (k : ℕ),
      ChainExecution sources initial ticks final ∧ ticks ≤ 20000*(initial.indices 0+1)^2 ∧
      Result initial final k := by
  obtain ⟨tn,nominal,k,logical,hTN,hCN,hNominal,hComputed,hScale,hU0,hV0,hNU,hNV,hXT,hYT,hTheta,hSigma⟩:=
    nominal_prefix initial hn hX hY hW hYX hWeights
  obtain ⟨coordinates,hTC,hCoordinates,hU,hV,hA,hB,hCP,hCR⟩:=
    coordinate_tail hNominal hX hY hXT hYT hTheta hSigma
  obtain ⟨final,hTR,hFinal,h0,hBits,hMeta,hFront,hMemory,hRegisters⟩:=restore_stage hCoordinates
  have hN0 : readVector (initial.indices 0) coordinates.memory (vectorBase initial 0)=
      readVector (initial.indices 0) nominal.memory (vectorBase initial 0) :=
    vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hCP
  have hN1 : readVector (initial.indices 0) coordinates.memory (vectorBase initial 1)=
      readVector (initial.indices 0) nominal.memory (vectorBase initial 1) :=
    vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hCP
  have hU0Final : readVector (initial.indices 0) final.memory (vectorBase initial 0)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) := by
    simpa only [hMemory,hN0] using hU0
  have hV0Final : readVector (initial.indices 0) final.memory (vectorBase initial 1)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0) i) := by
    simpa only [hMemory,hN1] using hV0
  have hUFinal : readVector (initial.indices 0) final.memory (vectorBase initial 4)=
      adjustedColumn (inputX initial) (inputY initial)
        (readVector (initial.indices 0) final.memory (vectorBase initial 0)) := by
    simpa only [hMemory,hN0] using hU
  have hVFinal : readVector (initial.indices 0) final.memory (vectorBase initial 5)=
      adjustedRow (inputX initial) (inputY initial)
        (readVector (initial.indices 0) final.memory (vectorBase initial 1)) := by
    simpa only [hMemory,hN1] using hV
  have hPure:=NLAIndividualAllocatedDirectionsMath.certificate hn (inputX initial) (inputY initial)
    hXY hYX (inputWeights initial) hWeights logical.memory k hComputed
    _ _ _ _ hU0Final hV0Final hUFinal hVFinal
  have hRef:=adjusted_reference_coordinates (inputX initial) (inputY initial) hXY hYX
    (readVector (initial.indices 0) final.memory (vectorBase initial 0))
    (readVector (initial.indices 0) final.memory (vectorBase initial 1))
  have hAFinal : readVector (initial.indices 0) final.memory (vectorBase initial 2)=
      inputY initial *ᵥ readVector (initial.indices 0) final.memory (vectorBase initial 4) := by
    rw [hUFinal,hRef.1]
    simpa only [hMemory,hN0] using hA
  have hBFinal : readVector (initial.indices 0) final.memory (vectorBase initial 3)=
      readVector (initial.indices 0) final.memory (vectorBase initial 5) ᵥ* inputX initial := by
    rw [hVFinal,hRef.2]
    simpa only [hMemory,hN1] using hB
  have hThetaFinal : final.registers 190=threshold (inputX initial) (inputY initial) := by
    rw [hRegisters]
    exact (hCR 190 (by decide)).trans hTheta
  have hJoinedNC:=NLARootSeedTriangularJoin.chain_append hTN _ coordinates _ hTC
  have hJoined:=NLARootSeedTriangularJoin.chain_append hJoinedNC _ final _ hTR
  refine ⟨tn+(4*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+
    2*(17*initial.indices 0+10))+24,final,k,?_,?_,
    ⟨hFinal,h0,hBits,hMeta,hFront,hThetaFinal,hPure,hAFinal,hBFinal⟩⟩
  · simpa only [nominalPrefixSources,coordinateTailSources,NLAIndividualAllocatedDirectionsProgram.sources,
      List.drop,List.take,List.cons_append,List.nil_append,List.append_assoc] using hJoined
  · unfold NLAOrdinaryRectangularProductProgram.clock
    nlinarith only [hCN,Nat.zero_le (initial.indices 0),Nat.zero_le (initial.indices 0*initial.indices 0)]

theorem Result.pc_transfer {initial final : MachineState} {k : ℕ}
    (h : Result initial final k) (pc : ℕ) : Result initial {final with pc:=pc} k :=
  ⟨h.persistent.pc_transfer pc,h.dimension,h.bits,h.metadata,h.frontier,h.theta,
    h.certificate,h.left_coordinates,h.right_coordinates⟩

theorem program_correct (initial : MachineState) (hp : initial.pc=0) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31)
    (hXY : inputX initial*inputY initial=1) (hYX : inputY initial*inputX initial=1)
    (hWeights : ∀ i,0 ≤ inputWeights initial i) :
    ∃ (ticks : ℕ) (final : MachineState) (k : ℕ),
      execute individualProgram ticks initial=some final ∧ Halted individualProgram final ∧
      ticks ≤ 20000*(initial.indices 0+1)^2 ∧ Result initial final k := by
  obtain ⟨ticks,final,k,hT,hC,hResult⟩:=full_chain initial hn hX hY hW hXY hYX hWeights
  exact ⟨ticks,{final with pc:=size},k,chain_executes hT hp,program_halted _ rfl,hC,hResult.pc_transfer size⟩

end NLAIndividualAllocatedDirections
end

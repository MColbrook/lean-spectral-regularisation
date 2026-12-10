module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeYTWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPackWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsNominalMathWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsBasesWork

@[expose] public section

/-! Actual Y-transpose and both real-to-complex packing calls. The nominal
complex words are tied to the logical sign run's actual memory witness. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAMatrixMemoryRefinement NLAMemoryBaseCompiler NLAIndividualPhysicalSigns NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def packingSources : List Program := (NLAIndividualAllocatedDirectionsProgram.sources.drop 9).take 6

theorem nominal_tail {initial current logical : MachineState} (h : Persistent initial current)
    (hn : 1 ≤ initial.indices 0)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hRel : StateRel 110900 110901 (initial.indices 31) logical current) :
    ∃ ticks final,ChainExecution packingSources current ticks final ∧
      ticks ≤ initial.indices 0*(11*initial.indices 0+21)+16*initial.indices 0+44 ∧
      Persistent initial final ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 0)=
        (fun i=>storedOutputDirection (initial.indices 0) logical.memory
          (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 1)=
        (fun i=>storedOutputDirection (initial.indices 0) logical.memory
          (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0) i) ∧
      readMatrix final.memory (ytBase initial) (initial.indices 0)=
        (readMatrix initial.memory (initial.indices 110002) (initial.indices 0)).transpose ∧
      readMatrix final.memory (xtBase initial) (initial.indices 0)=
        readMatrix current.memory (xtBase initial) (initial.indices 0) := by
  obtain ⟨tt,transposed,hTT,hClockT,hTransposed,hYTArray,hFrameT⟩:=materialize_yt h hn hY
  have hTM : ∀ a,a < ytBase initial ∨ ytBase initial+2*(initial.indices 0*initial.indices 0) ≤ a →
      transposed.memory a=current.memory a := hFrameT
  have hTPrefix : ∀ a,a < ytBase initial → transposed.memory a=current.memory a :=
    fun a ha=>hTM a (Or.inl ha)
  have hStart:=yt_vector_start initial
  have hBoth:=signs_before_yt initial
  have hUOut : transposed.indices 110010=vectorBase initial 0 :=
    hTransposed.parameters.vector_base ⟨0,by decide⟩
  have hUSource : transposed.indices 110030=signBase initial := hTransposed.parameters.sign_bases.1
  have hUSep : transposed.indices 110030+initial.indices 0 ≤ transposed.indices 110010 := by
    rw [hUSource,hUOut]
    omega
  obtain ⟨huLower,huUpper⟩:=hTransposed.parameters.vector_spans 110010 (by simp)
  obtain ⟨uState,hTU,hUState,hPackU,hFrameU,hRealsU⟩:=
    pack_stage hTransposed 110030 110010 (by decide) (by decide) hUSep huLower huUpper
  have hUM : ∀ a,a < vectorBase initial 0 ∨ vectorBase initial 0+2*initial.indices 0 ≤ a →
      uState.memory a=transposed.memory a := by simpa only [hUOut] using hFrameU
  have hUValues : ∀ i : Fin (initial.indices 0),
      transposed.memory (initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+i.val)=
        logical.memory (scaledOutputBase (initial.indices 0) (initial.indices 0)+i.val) :=
    logical_reals_before _ _ _ _ _ _ _ (by unfold signBase at hBoth;omega) hRel.memory hTPrefix
  have hUNominal : readVector (initial.indices 0) uState.memory (vectorBase initial 0)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) :=
    packed_logical _ _ _ _ _ _ _ (by simpa only [hUOut,hUSource,signBase] using hPackU) hUValues
  have hUPrefix : ∀ a,a < ytBase initial → uState.memory a=current.memory a := by
    intro a ha
    exact (hUM a (Or.inl (by omega))).trans (hTPrefix a ha)
  have hVOut : uState.indices 110011=vectorBase initial 1 :=
    hUState.parameters.vector_base ⟨1,by decide⟩
  have hVSource : uState.indices 110031=signBase initial+initial.indices 0 := hUState.parameters.sign_bases.2
  have hNext : vectorBase initial 0+2*initial.indices 0=vectorBase initial 1 := vector_base_next initial 0
  have hVSep : uState.indices 110031+initial.indices 0 ≤ uState.indices 110011 := by
    rw [hVSource,hVOut]
    omega
  obtain ⟨hvLower,hvUpper⟩:=hUState.parameters.vector_spans 110011 (by simp)
  obtain ⟨final,hTV,hFinal,hPackV,hFrameV,hRealsV⟩:=
    pack_stage hUState 110031 110011 (by decide) (by decide) hVSep hvLower hvUpper
  have hVM : ∀ a,a < vectorBase initial 1 ∨ vectorBase initial 1+2*initial.indices 0 ≤ a →
      final.memory a=uState.memory a := by simpa only [hVOut] using hFrameV
  have hVValues : ∀ i : Fin (initial.indices 0),
      uState.memory (initial.indices 31+(scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0)+i.val)=
        logical.memory (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0+i.val) :=
    logical_reals_before _ _ _ _ _ _ _ (by unfold signBase at hBoth;omega) hRel.memory hUPrefix
  have hVNominal : readVector (initial.indices 0) final.memory (vectorBase initial 1)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0) i) :=
    packed_logical _ _ _ _ _ _ _ (by simpa only [hVOut,hVSource,signBase,Nat.add_assoc] using hPackV) hVValues
  have hUFinal : readVector (initial.indices 0) final.memory (vectorBase initial 0)=
      (fun i=>storedOutputDirection (initial.indices 0) logical.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)) i) :=
    (vector_prefix _ _ _ _ _ (by omega) (fun a ha=>hVM a (Or.inl ha))).trans hUNominal
  have hYTAfterU : readMatrix uState.memory (ytBase initial) (initial.indices 0)=
      (readMatrix initial.memory (initial.indices 110002) (initial.indices 0)).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (by omega)
      (fun a ha=>hUM a (Or.inl ha))).trans hYTArray
  have hYTFinal : readMatrix final.memory (ytBase initial) (initial.indices 0)=
      (readMatrix initial.memory (initial.indices 110002) (initial.indices 0)).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (by omega)
      (fun a ha=>hVM a (Or.inl ha))).trans hYTAfterU
  have hXTBefore:=xt_before_yt initial
  have hXTAfterT : readMatrix transposed.memory (xtBase initial) (initial.indices 0)=
      readMatrix current.memory (xtBase initial) (initial.indices 0) :=
    NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hXTBefore
      (fun a ha=>hTPrefix a ha)
  have hXTAfterU : readMatrix uState.memory (xtBase initial) (initial.indices 0)=
      readMatrix current.memory (xtBase initial) (initial.indices 0) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (by omega)
      (fun a ha=>hUM a (Or.inl ha))).trans hXTAfterT
  have hXTFinal : readMatrix final.memory (xtBase initial) (initial.indices 0)=
      readMatrix current.memory (xtBase initial) (initial.indices 0) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (by omega)
      (fun a ha=>hVM a (Or.inl ha))).trans hXTAfterU
  have hJoinedU:=NLARootSeedTriangularJoin.chain_append hTT _ uState _ hTU
  have hJoined:=NLARootSeedTriangularJoin.chain_append hJoinedU _ final _ hTV
  refine ⟨tt+(8*initial.indices 0+11)+(8*initial.indices 0+11),final,?_,?_,
    hFinal,hUFinal,hVNominal,hYTFinal,hXTFinal⟩
  · simpa only [packingSources,NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc] using hJoined
  · omega

end NLAIndividualAllocatedDirectionsExecution
end

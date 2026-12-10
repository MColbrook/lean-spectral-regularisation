module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeYWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeXTWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMaterializeWeightsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsConventionalWork

@[expose] public section

/-! The first eight actual kernels build the marshaller's ordinary input
arrays from the caller's original X/Y/weight words in a fresh arena. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAMemoryBaseCompiler NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def preparationSources : List Program := NLAIndividualAllocatedDirectionsProgram.sources.take 8

theorem prepare_inputs (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,ChainExecution preparationSources initial ticks final ∧
      ticks ≤ 200*(initial.indices 0+1)^2 ∧ Persistent initial final ∧
      readMatrix final.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
        readMatrix initial.memory (initial.indices 110002) (initial.indices 0) ∧
      readMatrix final.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
        (readMatrix initial.memory (initial.indices 110001) (initial.indices 0)).transpose ∧
      ConventionalSignInputs false
        (fun i : Fin (initial.indices 0)=>initial.memory (initial.indices 110003+i.val))
        (fun i j=>(readMatrix initial.memory (initial.indices 110002) (initial.indices 0)) i j)
        (fun i j=>(readMatrix initial.memory (initial.indices 110001) (initial.indices 0)) j i)
        (virtualLeft (initial.indices 0)) (virtualRight (initial.indices 0)) (virtualWeights (initial.indices 0))
        (logicalView (initial.indices 31) final) := by
  let saved:=headerState initial
  have hSaved : Persistent initial saved := Persistent.header initial
  have hs:=program_correct headerAssignments {initial with pc:=0} rfl
  have heSaved : execute (program headerAssignments) 58 {initial with pc:=0}=some saved := by
    simpa only [saved,headerState,assignment_lengths.1] using hs.1
  have hTraceSaved : ChainExecution [program headerAssignments] initial 59 saved :=
    .cons _ [] initial saved saved 58 0 heSaved hs.2.1 (.nil saved)
  obtain ⟨ty,copied,hTraceY,hClockY,hCopied,hYCopy,hFrameY⟩:=materialize_y hSaved hY
  obtain ⟨tx,transposed,hTraceX,hClockX,hTransposed,hXTranspose,hFrameX⟩:=materialize_xt hCopied hn hX
  have hYXSpan : initial.indices 31+virtualLeft (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤
      initial.indices 31+virtualRight (initial.indices 0) := by
    simp only [virtualRight,pow_two] <;> omega
  have hYTranspose : readMatrix transposed.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 110002) (initial.indices 0) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hYXSpan
      (fun a ha=>hFrameX a (Or.inl ha))).trans hYCopy
  obtain ⟨tw,weighted,hTraceW,hClockW,hWeighted,hWeightWords,hFrameW⟩:=materialize_weights hTransposed hW
  have hXWSpan : initial.indices 31+virtualRight (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤
      initial.indices 31+virtualWeights (initial.indices 0) := by
    simp only [virtualWeights,pow_two] <;> omega
  have hYWSpan : initial.indices 31+virtualLeft (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤
      initial.indices 31+virtualWeights (initial.indices 0) := by omega
  have hYWeighted : readMatrix weighted.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 110002) (initial.indices 0) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hYWSpan
      (fun a ha=>hFrameW a (Or.inl ha))).trans hYTranspose
  have hXWeighted : readMatrix weighted.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
      (readMatrix initial.memory (initial.indices 110001) (initial.indices 0)).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hXWSpan
      (fun a ha=>hFrameW a (Or.inl ha))).trans hXTranspose
  let final:=run selectorSetup {weighted with pc:=0}
  have hFinal : Persistent initial final := (hWeighted.pc_transfer 0).run _ setup_selector_safe
  have hFinalMemory : final.memory=weighted.memory := run_memory _ {weighted with pc:=0}
  have hYFinal : readMatrix final.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 110002) (initial.indices 0) := by
    simpa only [hFinalMemory] using hYWeighted
  have hXFinal : readMatrix final.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
      (readMatrix initial.memory (initial.indices 110001) (initial.indices 0)).transpose := by
    simpa only [hFinalMemory] using hXWeighted
  have hFinalWeights : ∀ i : Fin (initial.indices 0),
      final.memory (initial.indices 31+virtualWeights (initial.indices 0)+i.val)=
        initial.memory (initial.indices 110003+i.val) := by
    simpa only [hFinalMemory] using hWeightWords
  have hN : weighted.indices 110000=initial.indices 0 := hWeighted.parameters.dimensions.1
  obtain ⟨hL,hR,hW',hA⟩:=hWeighted.parameters.virtual
  obtain ⟨h0,h12,h24,h25,h26⟩:=
    NLAIndividualAllocatedDirectionsABI.selector_values {weighted with pc:=0} hWeighted.parameters.constants.1
  have hInput : ConventionalSignInputs false
      (fun i : Fin (initial.indices 0)=>initial.memory (initial.indices 110003+i.val))
      (fun i j=>(readMatrix initial.memory (initial.indices 110002) (initial.indices 0)) i j)
      (fun i j=>(readMatrix initial.memory (initial.indices 110001) (initial.indices 0)) j i)
      (virtualLeft (initial.indices 0)) (virtualRight (initial.indices 0)) (virtualWeights (initial.indices 0))
      (logicalView (initial.indices 31) final) :=
    conventional_from_arrays _ _ _ final (h0.trans hN) (h12.trans hN)
      (h24.trans hL) (h25.trans hR) (h26.trans hW') hYFinal hXFinal hFinalWeights
  have hSelector:=program_correct selectorSetup {weighted with pc:=0} rfl
  have heSelector : execute (program selectorSetup) 5 {weighted with pc:=0}=some final := by
    simpa only [assignment_lengths.2.2.1] using hSelector.1
  have hTraceSelector : ChainExecution [program selectorSetup] weighted 6 final :=
    .cons _ [] weighted final final 5 0 heSelector hSelector.2.1 (.nil final)
  have hJoinedY:=NLARootSeedTriangularJoin.chain_append hTraceSaved _ copied _ hTraceY
  have hJoinedX:=NLARootSeedTriangularJoin.chain_append hJoinedY _ transposed _ hTraceX
  have hJoinedW:=NLARootSeedTriangularJoin.chain_append hJoinedX _ weighted _ hTraceW
  have hJoined:=NLARootSeedTriangularJoin.chain_append hJoinedW _ final _ hTraceSelector
  let ticks:=59+ty+tx+tw+6
  refine ⟨ticks,final,?_,?_,hFinal,hYFinal,hXFinal,hInput⟩
  · simpa only [preparationSources,NLAIndividualAllocatedDirectionsProgram.sources,List.take,
      List.cons_append,List.nil_append,List.append_assoc] using hJoined
  · dsimp only [ticks]
    nlinarith only [hClockY,hClockX,hClockW,Nat.zero_le (initial.indices 0),
      Nat.zero_le (initial.indices 0*initial.indices 0)]

end NLAIndividualAllocatedDirectionsExecution
end

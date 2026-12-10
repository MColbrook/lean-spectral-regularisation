module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateOuterWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateFillWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateProductWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateDifferenceWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateFinishWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsRootWork

@[expose] public section

/-! Complete actual generic complex rank-one update. All stage values,
executions, frames and clocks are built internally from four raw spans. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdate
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateGeometry NLAIndividualComplexRankOneUpdateData
  NLAIndividualComplexRankOneUpdateExecution

structure Result (q R : ℕ) (initial final : MachineState) : Prop where
  persistent : Persistent q R initial final
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  high : ∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → final.indices i=initial.indices i
  frontier : final.indices 31=endPointer q R (initial.indices 0) (initial.indices 31)
  outer : readMatrix final.memory (initial.indices 31) (initial.indices 0)=inputOuter initial
  constant : readMatrix final.memory (fillBase q R initial) (initial.indices 0)=Matrix.of (fun _ _=> -inputScalar initial)
  scaled : readMatrix final.memory (scaledBase q R initial) (initial.indices 0)= (-inputScalar initial) • inputOuter initial
  matrix : readMatrix final.memory (outputBase q R initial) (initial.indices 0)=inputB initial+inputScalar initial • inputOuter initial

theorem full_chain {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState)
    (hB : initial.indices 111001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 111002+2*initial.indices 0 ≤ initial.indices 31)
    (hRow : initial.indices 111003+2*initial.indices 0 ≤ initial.indices 31)
    (hT : initial.indices 111004+2 ≤ initial.indices 31) :
    ∃ (ticks : ℕ) (final : MachineState),
      ChainExecution (sources scheme) initial ticks final ∧
      ticks ≤ coefficient q R*(initial.indices 0+1)^2 ∧ Result q R initial final := by
  obtain ⟨hTH,hHeader,hDim,hFront⟩:=header_stage q R initial
  obtain ⟨to_,outer,hTO,hCO,hOuter,hP,hMO⟩:=outer_stage scheme hq hHeader hDim hFront hU hRow
  obtain ⟨filled,hTF,hFilled,hF,hMF⟩:=fill_stage hOuter hT
  have hPFill : readMatrix filled.memory (initial.indices 31) (initial.indices 0)=inputOuter initial :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (outer_covers q R initial)
      (fun a ha=>hMF a (Or.inl ha))).trans hP
  obtain ⟨tp,scaled,hTP,hCP,hScaled,hS,hMP⟩:=product_stage hFilled hPFill hF
  obtain ⟨td,updated,hTD,hCD,hUpdated,hBNew,hMD⟩:=difference_stage hScaled hB hS
  obtain ⟨final,hTR,hFinal,h0,hBits,hMetadata,hEnd,hHigh,hMemory,hRegisters⟩:=finish_stage hUpdated
  have hb:=buffer_order q R initial
  have hn:=next_buffers q R initial
  have ho:=outer_covers q R initial
  have hPBeforeScaled : initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ scaledBase q R initial := by omega
  have hPBeforeOutput : initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ outputBase q R initial := by omega
  have hFBeforeOutput : fillBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ outputBase q R initial := by omega
  have hPScaled : readMatrix scaled.memory (initial.indices 31) (initial.indices 0)=inputOuter initial :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hPBeforeScaled
      (fun a ha=>hMP a (Or.inl ha))).trans hPFill
  have hPUpdated : readMatrix updated.memory (initial.indices 31) (initial.indices 0)=inputOuter initial :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hPBeforeOutput
      (fun a ha=>hMD a (Or.inl ha))).trans hPScaled
  have hFScaled : readMatrix scaled.memory (fillBase q R initial) (initial.indices 0)=
      Matrix.of (fun _ _=> -inputScalar initial) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hn.1.le
      (fun a ha=>hMP a (Or.inl ha))).trans hF
  have hFUpdated : readMatrix updated.memory (fillBase q R initial) (initial.indices 0)=
      Matrix.of (fun _ _=> -inputScalar initial) :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hFBeforeOutput
      (fun a ha=>hMD a (Or.inl ha))).trans hFScaled
  have hSUpdated : readMatrix updated.memory (scaledBase q R initial) (initial.indices 0)=
      (-inputScalar initial) • inputOuter initial :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ hn.2.1.le
      (fun a ha=>hMD a (Or.inl ha))).trans hS
  have hPFinal : readMatrix final.memory (initial.indices 31) (initial.indices 0)=inputOuter initial := by
    simpa only [hMemory] using hPUpdated
  have hFFinal : readMatrix final.memory (fillBase q R initial) (initial.indices 0)=
      Matrix.of (fun _ _=> -inputScalar initial) := by simpa only [hMemory] using hFUpdated
  have hSFinal : readMatrix final.memory (scaledBase q R initial) (initial.indices 0)=
      (-inputScalar initial) • inputOuter initial := by simpa only [hMemory] using hSUpdated
  have hBFinal : readMatrix final.memory (outputBase q R initial) (initial.indices 0)=
      inputB initial+inputScalar initial • inputOuter initial := by simpa only [hMemory] using hBNew
  have hJoinO:=NLARootSeedTriangularJoin.chain_append hTH _ outer _ hTO
  have hJoinF:=NLARootSeedTriangularJoin.chain_append hJoinO _ filled _ hTF
  have hJoinP:=NLARootSeedTriangularJoin.chain_append hJoinF _ scaled _ hTP
  have hJoinD:=NLARootSeedTriangularJoin.chain_append hJoinP _ updated _ hTD
  have hJoin:=NLARootSeedTriangularJoin.chain_append hJoinD _ final _ hTR
  let ticks:=242+(to_+4)+(6*(initial.indices 0*initial.indices 0)+14)+(tp+6)+(td+6)+226
  have hClock : ticks ≤ coefficient q R*(initial.indices 0+1)^2 := by
    have hSmall : ticks ≤ to_+494+(6*(initial.indices 0*initial.indices 0)+4)+
        (26*(initial.indices 0*initial.indices 0)+23)+(18*(initial.indices 0*initial.indices 0)+21) := by
      dsimp only [ticks]
      omega
    exact hSmall.trans (quadratic_clock q R (initial.indices 0) to_ hCO)
  refine ⟨ticks,final,?_,hClock,⟨hFinal,h0,hBits,hMetadata,hHigh,hEnd,hPFinal,hFFinal,hSFinal,hBFinal⟩⟩
  simpa only [NLAIndividualComplexRankOneUpdateCode.sources,outerSources,fillSources,
    productSources,differenceSources,List.cons_append,List.nil_append,List.append_assoc] using hJoin

theorem Result.pc_transfer {q R : ℕ} {initial final : MachineState}
    (h : Result q R initial final) (pc : ℕ) : Result q R initial {final with pc:=pc} :=
  ⟨h.persistent.pc_transfer pc,h.dimension,h.bits,h.metadata,h.high,h.frontier,
    h.outer,h.constant,h.scaled,h.matrix⟩

theorem program_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hp : initial.pc=0)
    (hB : initial.indices 111001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 111002+2*initial.indices 0 ≤ initial.indices 31)
    (hRow : initial.indices 111003+2*initial.indices 0 ≤ initial.indices 31)
    (hT : initial.indices 111004+2 ≤ initial.indices 31) :
    ∃ (ticks : ℕ) (final : MachineState),
      execute (updateProgram scheme) ticks initial=some final ∧ Halted (updateProgram scheme) final ∧
      ticks ≤ coefficient q R*(initial.indices 0+1)^2 ∧ Result q R initial final := by
  obtain ⟨ticks,final,hChain,hClock,hResult⟩:=full_chain scheme hq initial hB hU hRow hT
  exact ⟨ticks,{final with pc:=size scheme},chain_executes scheme hChain hp,
    program_halted scheme _ rfl,hClock,hResult.pc_transfer (size scheme)⟩

end NLAIndividualComplexRankOneUpdate
end

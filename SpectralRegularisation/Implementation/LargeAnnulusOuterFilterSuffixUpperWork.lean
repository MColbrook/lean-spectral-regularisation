module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterFilterSuffixWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterFilterPreparationWork

@[expose] public section

/-! The terminal geometric disk is consumed by actual argument preparation,
stable filtering and counter advance. A single fixed capture witness is a
ghost premise of this local bridge; the ordinary outer theorem will derive
it once from the derivative-root approximation promise. Factorization is
derived internally from ordinary monicity and degree, not a runtime input. -/
/-! Attribution: the frozen LargeAnnulusOuterFilterSuffixWork proof is reused below.
Only the stated upper-memory frame is strengthened; unchanged proof material
receives zero repeated credit. Original source SHA256 71fd4406b5d17e6faaf32cc0e4db6e4b75e48ca279ac7a4b946120ee465eca49. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterFilterSuffixUpper
open Polynomial DeterministicSpectralRegularisation
  NLALargeAnnulusOuterProgram NLALargeAnnulusOuterFilterPreparation
  NLALargeAnnulusOuterFilterCalls NLAComplexProjectionMemory
open scoped BigOperators

open NLALargeAnnulusOuterFilterSuffix

theorem filter_suffix {α : Type*} (radix m B source F remaining : ℕ)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (values : α → ℂ) (labels : List α) (i : α) (hi : i ∈ labels) (z : ℂ)
    (hMatch : ‖values i-z‖ ≤ NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (hFixed : FixedCapture m p z) (initial : MachineState)
    (hpc : initial.pc=address radix 9) (hM : initial.indices 30000=m)
    (hCount : initial.indices 30010=labels.length) (hSource : initial.indices 30011=source)
    (hArena : initial.indices 30013=F) (hFront : initial.indices 30012=F+4*labels.length)
    (hRemaining : initial.indices 30014=remaining)
    (hZero : initial.indices 30004=0) (hOne : initial.indices 30005=1)
    (hA : initial.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (hRead : ReadsComplex initial.memory source (labels.map values))
    (hFresh : source+2*labels.length ≤ F)
    (hDisk : NLALargeAnnulusChainGeometryExecution.TerminalDisk m B p
      (NLACoordinateMedian.centre (labels.map values)) initial) :
    ∃ ticks final kept,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=(if remaining-1=0 then address radix 13 else address radix 3) ∧
      ticks ≤ 17*labels.length+30 ∧
      kept=NLAMedianDiskFilter.filterDisk values (NLAThreeShellCentreMachine.outputCentre initial)
        (((m+3 : ℕ):ℝ)*initial.registers 12+
          NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ))) labels ∧
      i ∈ kept ∧ 0 < kept.length ∧ kept.length ≤ labels.length/2 ∧ kept ⊆ labels ∧
      final.indices 30010=kept.length ∧ final.indices 30011=F ∧
      final.indices 30012=F+4*labels.length ∧ final.indices 30014=remaining-1 ∧
      F+2*kept.length ≤ final.indices 30012 ∧
      ReadsComplex final.memory F (kept.map values) ∧
      (∀ x,x < F ∨ F+4*labels.length ≤ x → final.memory x=initial.memory x) ∧
      (∀ j,20 ≤ j → j≠30010 → j≠30011 → j≠30014 → final.indices j=initial.indices j) ∧
      (∀ j,11 ≤ j → final.registers j=initial.registers j) := by
  let eta:=NLARootRadiusEndpoints.threshold B
  let scale:ℝ:=((m+3 : ℕ):ℝ)
  let Y:=NLAThreeShellCentreMachine.outputCentre initial
  let R:=initial.registers 12
  let kept:=NLAMedianDiskFilter.filterDisk values Y (scale*R+eta/(100*scale)) labels
  obtain ⟨_,_,r0,_,_,hr0,hMove,hR,hThin,_,hMass⟩:=hDisk
  have heta : 0 < eta := by dsimp [eta,NLARootRadiusEndpoints.threshold];positivity
  have hScale : (1:ℝ) ≤ scale := by
    dsimp [scale]
    exact_mod_cast (show 1 ≤ m+3 by omega)
  obtain ⟨roots,hFactor⟩:=NLARootConfiguration.exists_monic_root_factorization p hMonic hDegree
  have hCapture : ‖z-Y‖ ≤ scale*R := hFixed roots hFactor Y R hR.le (hMass roots hFactor).2
  obtain ⟨ready,hPrepare,hReadyPc,hReady0,hReady15,hReady16,hReadyCentre,hThreshold,
    hReadyMem,hReadyIndex,hReadyReals⟩:=filter_prepare radix m Y R (eta/(100*scale)) initial
      hpc hM rfl rfl hA hZero
  have hReadyN : ready.indices 0=labels.length := hReady0.trans hCount
  have hReadySource : ready.indices 15=source := hReady15.trans hSource
  have hReadyArena : ready.indices 16=F := hReady16.trans hArena
  have hInput : (List.range (ready.indices 0)).map (NLAComplexDiskFilterExecution.inputValue ready)=
      labels.map values := by
    apply input_model_of_reads ready (labels.map values)
    · simpa only [List.length_map] using hReadyN
    · rw [hReadySource,hReadyMem]
      exact hRead
  have hSep : Disjoint (Set.Ico (ready.indices 15) (ready.indices 15+2*ready.indices 0))
      (Set.Ico (ready.indices 16) (ready.indices 16+2*ready.indices 0)) := by
    rw [hReadySource,hReadyArena,hReadyN]
    exact NLAComplexMedianFilterExecution.source_arena_disjoint source F labels.length hFresh
  have hMoveReady : r0/3 < ‖(⟨ready.registers 8,ready.registers 9⟩ : ℂ)-
      NLACoordinateMedian.centre (labels.map values)‖ := by
    rw [hReadyCentre]
    exact hMove
  have hCaptureReady : ‖z-(⟨ready.registers 8,ready.registers 9⟩ : ℂ)‖ ≤ scale*R := by
    rw [hReadyCentre]
    exact hCapture
  have hFiltered:=filter_call radix values labels i hi z eta scale R r0 heta hScale hR.le
    hr0 hThin ready hReadyPc hInput hSep hThreshold hMoveReady hMatch hCaptureReady
  rw [hReadyCentre] at hFiltered
  obtain ⟨filterTicks,filtered,hFilter,hFilteredPc,hFilterClock,hKeep,hPos,hHalf,h0,_,h15,_,
    _,hFilteredRead,_,hFilterMem,hFilterIndex,hFilterReals⟩:=hFiltered
  have hFilteredSource : filtered.indices 15=F := h15.trans hReadyArena
  have hFilteredZero : filtered.indices 30004=0 :=
    (hFilterIndex 30004 (by decide)).trans
      ((hReadyIndex 30004 (by decide) (by decide) (by decide)).trans hZero)
  have hFilteredOne : filtered.indices 30005=1 :=
    (hFilterIndex 30005 (by decide)).trans
      ((hReadyIndex 30005 (by decide) (by decide) (by decide)).trans hOne)
  have hFilteredRemaining : filtered.indices 30014=remaining :=
    (hFilterIndex 30014 (by decide)).trans
      ((hReadyIndex 30014 (by decide) (by decide) (by decide)).trans hRemaining)
  obtain ⟨final,hAdvance,hFinalPc,hNewCount,hNewSource,hNewRemaining,hAdvanceMem,hAdvanceReals,hAdvanceIndex⟩:=
    advance_call radix remaining filtered hFilteredPc hFilteredRemaining hFilteredZero hFilteredOne
  have hFinalIndex : ∀ j,20 ≤ j → j≠30010 → j≠30011 → j≠30014 →
      final.indices j=initial.indices j := by
    intro j hj h10 h11 h14
    exact (hAdvanceIndex j h10 h11 h14).trans ((hFilterIndex j hj).trans
      (hReadyIndex j (by omega) (by omega) (by omega)))
  have hFrontFinal : final.indices 30012=F+4*labels.length :=
    (hFinalIndex 30012 (by decide) (by decide) (by decide) (by decide)).trans hFront
  have hHalfLabels : kept.length ≤ labels.length/2 := by
    change filtered.indices 0=kept.length at h0
    rw [h0,hReadyN] at hHalf
    exact hHalf
  have hAll : execute (outerProgram radix) (12+filterTicks+4) initial=some final := by
    rw [show 12+filterTicks+4=12+(filterTicks+4) by omega,
      execute_add,hPrepare,Option.bind_some,execute_add,hFilter,Option.bind_some]
    exact hAdvance
  refine ⟨12+filterTicks+4,final,kept,hAll,hFinalPc,(by omega),rfl,hKeep,?_,hHalfLabels,?_,
    hNewCount.trans h0,hNewSource.trans hFilteredSource,hFrontFinal,hNewRemaining,?_,?_,?_,hFinalIndex,?_⟩
  · rw [h0] at hPos
    exact hPos
  · intro j hj
    exact (List.mem_filter.mp hj).1
  · rw [hFrontFinal]
    omega
  · rw [hAdvanceMem,←hFilteredSource]
    exact hFilteredRead
  · intro x hx
    have hOutside : x ∉ Set.Ico (ready.indices 16) (ready.indices 16+2*kept.length) := by
      rw [hReadyArena]
      simp only [Set.mem_Ico]
      omega
    exact (congrFun hAdvanceMem x).trans ((hFilterMem x hOutside).trans (congrFun hReadyMem x))
  · intro j hj
    exact (congrFun hAdvanceReals j).trans ((hFilterReals j (by omega)).trans
      (hReadyReals j (by omega) (by omega) (by omega) (by omega) (by omega)))

end NLALargeAnnulusOuterFilterSuffixUpper
end

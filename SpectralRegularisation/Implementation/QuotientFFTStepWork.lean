module

public import SpectralRegularisation.Implementation.QuotientFFTAdvanceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootFFTIndexPrimitives
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTInvariant NLAQuotientFFTGeometry NLAQuotientFFTControl
open NLAQuotientFFTActualProgram NLAQuotientFFTAdvance

theorem body_execution (ell D step source arena stage current dest other : ℕ)
    (initial s : MachineState) (hp : s.pc=address halvingProgram powerProgram 4)
    (hs : stage < ell) (hD0 : 0 < D) (hD : step*(2^(ell-1))=D)
    (hSource : source+bufferSpan ell D ≤ arena)
    (h : RunInvariant ell D step source arena initial stage current dest other s) :
    ∃ticks,∃final,execute code ticks s=some final ∧ ticks ≤ 200*((2^ell)*D)+50 ∧
      final.pc=address halvingProgram powerProgram 9 ∧
      final.indices 63105=stage ∧ final.indices 63100=ell ∧ final.indices 63191=1 ∧
      RunInvariant ell D step source arena initial (stage+1) dest other dest
        (countedLoopBump final 63105 63191 (address halvingProgram powerProgram 3)) := by
  let mid:=prepared halvingProgram powerProgram 4 5 halfAssignments s
  have hPrepareHalf:=half_prepared ell D step source arena (2^ell) stage (2^stage)
    (2^(ell-stage)) current dest other s h.cached
  have hMid : RunInvariant ell D step source arena initial stage current dest other mid :=
    prepared_invariant halvingProgram powerProgram ell D step source arena stage current dest other 4 5
      halfAssignments (Or.inr (Or.inr (Or.inl rfl))) initial s h hPrepareHalf.1
  have eMid : execute code 2 s=some mid :=
    setup_execution halvingProgram powerProgram 4 5 halfAssignments (by decide) rfl s hp
  have hHalfInput : mid.indices 62200=2^(ell-stage) := by
    simpa only [mid,prepared_indices] using hPrepareHalf.2
  obtain ⟨halved,eHalf,pHalf,hq,_hr,mHalf,rHalf,nHalf⟩:=half_call mid rfl
  have hQ : halved.indices 62201=(2^(ell-stage))/2 := by simpa only [hHalfInput] using hq
  have hHalfCached :=cached_of_high _ _ _ _ _ _ _ _ _ _ _ _ mid halved hMid.cached
    (fun i hi=>nHalf i (Or.inr (by omega)))
  have hHalved : RunInvariant ell D step source arena initial stage current dest other halved :=
    invariant_transfer _ _ _ _ _ _ _ _ _ initial mid halved hMid hHalfCached mHalf
      (fun i hi=>nHalf i (Or.inr (by omega))) (fun i _=>congrFun rHalf i)
  let ready:=prepared halvingProgram powerProgram 6 7 stageAssignments halved
  have hPrepareStage:=stage_prepared ell D step source arena (2^ell) stage (2^stage)
    (2^(ell-stage)) current dest other halved hHalved.cached
  have hReady : RunInvariant ell D step source arena initial stage current dest other ready :=
    prepared_invariant halvingProgram powerProgram ell D step source arena stage current dest other 6 7
      stageAssignments (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) initial halved hHalved hPrepareStage.1
  have eReady : execute code 8 halved=some ready :=
    setup_execution halvingProgram powerProgram 6 7 stageAssignments (by decide) rfl halved pHalf
  have hReadyData : ready.indices 63114=(2^(ell-stage))/2 ∧ ready.indices 55100=D ∧
      ready.indices 55101=2^stage ∧ ready.indices 55102=(2^(ell-stage))/2 ∧
      ready.indices 55103=step ∧ ready.indices 55104=current ∧ ready.indices 55105=dest := by
    simpa only [ready,prepared_indices,hQ] using hPrepareStage.2
  have hVolume : NLAQuotientFFTStageGeometry.bufferWords D (2^stage) ((2^(ell-stage))/2)=bufferSpan ell D := by
    unfold NLAQuotientFFTStageGeometry.bufferWords bufferSpan
    rw [stage_volume ell stage D hs]
    ring
  have hSep : current+NLAQuotientFFTStageGeometry.bufferWords D (2^stage) ((2^(ell-stage))/2) ≤ dest ∨
      dest+NLAQuotientFFTStageGeometry.bufferWords D (2^stage) ((2^(ell-stage))/2) ≤ current := by
    rw [hVolume]
    exact buffers_separate ell D arena source stage current dest other hSource hReady.buffers hReady.sourcePosition
  obtain ⟨stageTicks,out,eStage,pStage,hStageClock,hStage⟩:=stage_call D (2^stage) ((2^(ell-stage))/2)
    step current dest ready rfl hReadyData.2.1 hReadyData.2.2.1 hReadyData.2.2.2.1
      hReadyData.2.2.2.2.1 hReadyData.2.2.2.2.2.1 hReadyData.2.2.2.2.2.2
      (Nat.le_of_eq (capacity_for_stage ell stage D step hs hD)) hSep
  have hOutCached :=cached_of_high _ _ _ _ _ _ _ _ _ _ _ _ ready out hReady.cached
    (fun i hi=>hStage.indexFrame i (by omega))
  let final:=prepared halvingProgram powerProgram 8 9 advanceAssignments out
  have eFinal : execute code 7 out=some final :=
    setup_execution halvingProgram powerProgram 8 9 advanceAssignments (by decide) rfl out pStage
  have hFinalData : final.indices 63105=stage ∧ final.indices 63100=ell ∧ final.indices 63191=1 := by
    simp [final,prepared_indices,advanceAssignments,run,applyAssignment,value,destination,
      hOutCached.counter_eq,hOutCached.exponent_eq,hOutCached.one_eq]
  refine ⟨2+(3*((2^(ell-stage))/2)+7)+8+(stageTicks+1)+7,final,?_,
    iteration_clock_bound ell D stage stageTicks hD0 hs
      (hStageClock.trans (stage_clock_capacity ell D stage hD0 hs)),
    rfl,hFinalData.1,hFinalData.2.1,hFinalData.2.2,
    advance_invariant halvingProgram powerProgram ell D step source arena stage current dest other
      initial ready out hs hD0 hD hReady hReadyData.1 hStage⟩
  have eHalf' : execute code (3*((2^(ell-stage))/2)+7) mid=some halved :=
    by simpa only [hHalfInput] using eHalf
  rw [execute_add,execute_add,execute_add,execute_add,eMid,Option.bind_some,eHalf',Option.bind_some,
    eReady,Option.bind_some,eStage,Option.bind_some,eFinal]

end NLAQuotientFFTStep

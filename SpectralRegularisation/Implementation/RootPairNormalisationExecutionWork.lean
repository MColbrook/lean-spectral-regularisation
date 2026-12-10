module

public import SpectralRegularisation.Implementation.RootPairNormalisationPositiveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem normalisationProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ ticks f,execute normalisationProgram ticks s=some f ∧ Halted normalisationProgram f ∧
      ticks ≤ 7*s.indices 0+100 ∧ Output s f := by
  classical
  obtain ⟨hSave,hSaveHalt⟩:=save_execute s hpc
  obtain ⟨ts,u,hScale,hScaleHalt,hScaleTime,hScaleOut⟩:=
    NLARootPairScaling.scalingProgram_correct_with_quality {saveState s with pc:=0} rfl
  obtain ⟨hCache,hCacheHalt⟩:=cache_execute {u with pc:=0} rfl
  let v:=cacheState {u with pc:=0}
  have hReady : Ready s v := cache_ready s u hScaleOut
  have hFrameSU : Frame s u := ((frame_save s).pc_transfer 0).trans (Frame.of_scaling hScaleOut)
  have hFrameSV : Frame s v := (hFrameSU.pc_transfer 0).trans (frame_cache {u with pc:=0})
  have hReady0:=hReady.pc_transfer 0
  have hBits : (selectedState {v with pc:=0}).indices 0=s.indices 0 :=
    hFrameSV.indices 0 (Or.inl rfl)
  have hSelected : ∃ tc w,execute (selectProgram zeroFinishProgram positiveProgram) tc {v with pc:=0}=some w ∧
      Halted (selectProgram zeroFinishProgram positiveProgram) w ∧
      tc ≤ 7*s.indices 0+29 ∧ Frame {v with pc:=0} w ∧ Core s w := by
    by_cases hc : v.registers 4=0
    · let z:=zeroFinishState (selectedState {v with pc:=0})
      obtain ⟨hz,hzh⟩:=zeroFinish_execute (selectedState {v with pc:=0}) rfl
      have he:=select_zero zeroFinishProgram positiveProgram {v with pc:=0} z 11 rfl hc hz hzh
      have hCore : Core s z := Core.zero hReady0.selected (by simpa [selectedState] using hc)
      have hFrame : Frame {v with pc:=0} z := (frame_selected {v with pc:=0}).trans
        (frame_zeroFinish (selectedState {v with pc:=0}))
      exact ⟨2+11,relocateState 2 z,he.1,he.2,by omega,hFrame.relocate 2,hCore.relocate 2⟩
    · have hC : pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) ≠ 0 := by
        intro hzero
        exact hc ((hReady.scaleArg.trans hReady.scale).trans hzero)
      obtain ⟨w,hr,hh,hf,hcCore⟩:=positive_correct s (selectedState {v with pc:=0}) rfl
        hReady0.selected.toCacheWords hBits hC
      have he:=select_positive zeroFinishProgram positiveProgram {v with pc:=0} w
        (7*s.indices 0+27) rfl hc hr hh
      exact ⟨2+(7*s.indices 0+27),relocateState (2+zeroFinishProgram.length) w,
        he.1,he.2,by omega,((frame_selected {v with pc:=0}).trans hf).relocate _,hcCore.relocate _⟩
  obtain ⟨tc,w,hSelect,hSelectHalt,hSelectTime,hFrameSelect,hCore⟩:=hSelected
  let third:=selectProgram zeroFinishProgram positiveProgram
  let f2:=relocateState cacheProgram.length w
  have hRun2:=execute_sequence cacheProgram third {u with pc:=0} v w 7 tc hCache hCacheHalt hSelect
  have hHalt2:=halted_sequence cacheProgram third w hSelectHalt
  let second:=sequenceProgram cacheProgram third
  let f1:=relocateState NLARootPairScaling.scalingProgram.length f2
  have hRun1:=execute_sequence NLARootPairScaling.scalingProgram second
    {saveState s with pc:=0} u f2 ts (7+1+tc) hScale hScaleHalt hRun2
  have hHalt1:=halted_sequence NLARootPairScaling.scalingProgram second f2 hHalt2
  let rest:=sequenceProgram NLARootPairScaling.scalingProgram second
  have hRun:=execute_sequence saveProgram rest s (saveState s) f1
    4 (ts+1+(7+1+tc)) hSave hSaveHalt hRun1
  have hHalt:=halted_sequence saveProgram rest f1 hHalt1
  have hFrame : Frame s w := (hFrameSV.pc_transfer 0).trans hFrameSelect
  refine ⟨4+1+(ts+1+(7+1+tc)),relocateState saveProgram.length f1,hRun,hHalt,by omega,?_⟩
  apply Output.of_core
  · exact ((hFrame.relocate cacheProgram.length).relocate NLARootPairScaling.scalingProgram.length).relocate saveProgram.length
  · exact ((hCore.relocate cacheProgram.length).relocate NLARootPairScaling.scalingProgram.length).relocate saveProgram.length

theorem normalisationProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ ticks f,execute (embedProgram before normalisationProgram after stop) ticks s=some f ∧
      (embedProgram before normalisationProgram after stop)[f.pc]?=some stop ∧
      ticks ≤ 7*s.indices 0+100 ∧ Output s f := by
  obtain ⟨t,u,hr,hh,ht,hout⟩:=normalisationProgram_correct {s with pc:=0} rfl
  have he:=embedProgram_execute before normalisationProgram after stop t {s with pc:=0} u hr
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he
  refine ⟨t,relocateState before.length u,he,
    embedProgram_halt_target before normalisationProgram after stop u hh,ht,?_⟩
  apply Output.of_core
  · exact ⟨hout.memory,hout.indices,hout.reals⟩
  · exact ⟨hout.original,hout.scale,hout.scaled0,hout.scaled1,hout.scaled2,hout.scaled3,
      hout.squareSum,hout.flag,hout.lower,hout.upper,hout.radius,
      hout.normalised0,hout.normalised1,hout.normalised2,hout.normalised3⟩

end NLARootPairNormalisation
end

module

public import SpectralRegularisation.Implementation.RootPairNormalisationOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLARootPositiveSquareBisection

theorem positive_correct (initial start : MachineState) (hpc : start.pc=0)
    (hCache : CacheWords initial start) (hBits : start.indices 0=initial.indices 0)
    (hScale : pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3) ≠ 0) :
    ∃ f,execute positiveProgram (7*initial.indices 0+27) start=some f ∧
      Halted positiveProgram f ∧ Frame start f ∧ Core initial f := by
  let u:=feedState start
  obtain ⟨hFeed,hFeedHalt⟩:=feed_execute start hpc
  obtain ⟨v,hBisection,hBisectionHalt,hBOut⟩:=
    NLARootPositiveSquareBisectionProgram.bisectionProgram_correct {u with pc:=0} rfl
  have hBQRun : execute NLARootPositiveSquareBisectionProgram.bisectionProgram
      (7*initial.indices 0+6) {u with pc:=0}=some v := by
    simpa [u,feedState,hBits] using hBisection
  have hSaved : CacheWords initial v := (hCache.feed.pc_transfer 0).bisection hBOut
  have hLo : v.registers 1=(bounds (pairQ (initial.registers 0) (initial.registers 1)
      (initial.registers 2) (initial.registers 3)) (initial.indices 0)).1 := by
    simpa [u,feedState,hCache.squareSum,hBits] using hBOut.lower
  have hHi : v.registers 2=(bounds (pairQ (initial.registers 0) (initial.registers 1)
      (initial.registers 2) (initial.registers 3)) (initial.indices 0)).2 := by
    simpa [u,feedState,hCache.squareSum,hBits] using hBOut.upper
  have hNN : 0 ≤ pairScale (initial.registers 0) (initial.registers 1)
      (initial.registers 2) (initial.registers 3) := NLAPairScaleArithmetic.scale_nonnegative _ _ _ _
  have hp := lt_of_le_of_ne hNN (Ne.symm hScale)
  obtain ⟨hqLo,hqHi,_⟩:=NLAPairScaleArithmetic.grouped_spec
    (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3) hp
  have hU : 1 ≤ v.registers 2 := by
    rw [hHi]
    exact bounds_upper_ge_one _ hqLo hqHi _
  have hUne : v.registers 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hU)
  obtain ⟨hFinish,hFinishHalt⟩:=positiveFinish_execute {v with pc:=0} rfl hUne
  let f0:=positiveFinishState {v with pc:=0}
  have hCore : Core initial f0 := Core.positive (hSaved.pc_transfer 0) hScale hLo hHi
  have hFrame : Frame {u with pc:=0} f0 :=
    ((Frame.of_bisection hBOut).pc_transfer 0).trans (frame_positiveFinish {v with pc:=0})
  have hInner:=execute_sequence NLARootPositiveSquareBisectionProgram.bisectionProgram
    positiveFinishProgram {u with pc:=0} v f0 (7*initial.indices 0+6) 18
    hBQRun hBisectionHalt hFinish
  have hInnerHalt:=halted_sequence NLARootPositiveSquareBisectionProgram.bisectionProgram
    positiveFinishProgram f0 hFinishHalt
  let inner:=sequenceProgram NLARootPositiveSquareBisectionProgram.bisectionProgram positiveFinishProgram
  let f1:=relocateState NLARootPositiveSquareBisectionProgram.bisectionProgram.length f0
  have hRun:=execute_sequence feedProgram inner start u f1 1 ((7*initial.indices 0+6)+1+18)
    hFeed hFeedHalt hInner
  have hHalt:=halted_sequence feedProgram inner f1 hInnerHalt
  refine ⟨relocateState feedProgram.length f1,?_,hHalt,?_,?_⟩
  · rw [show 7*initial.indices 0+27=1+1+((7*initial.indices 0+6)+1+18) by omega]
    exact hRun
  · exact (((frame_feed start).pc_transfer 0).trans
      (hFrame.relocate NLARootPositiveSquareBisectionProgram.bisectionProgram.length)).relocate feedProgram.length
  · exact (hCore.relocate NLARootPositiveSquareBisectionProgram.bisectionProgram.length).relocate feedProgram.length

end NLARootPairNormalisation
end

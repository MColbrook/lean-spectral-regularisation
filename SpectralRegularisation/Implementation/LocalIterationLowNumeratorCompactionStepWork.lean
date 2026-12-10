module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionCopiedStepWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionStateWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionBodyExecutionWork

@[expose] public section

/-! The complete actual scan body preserves the reviewed compaction
invariant after the actual scan increment. No branch, copied-row or
coverage-preservation oracle is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionStep
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCompactionData NLALocalIterationLowNumeratorCompactionState
open NLALocalIterationLowNumeratorCompactionCopiedStep

theorem step {original input initial final : MachineState} {j q q' : ℕ}
    (hOld : Prefix original input j q initial)
    (h : NLALocalIterationLowNumeratorCompactionBodyExecution.Result original j q q' initial final)
    (hj : j < original.indices 1) (pc : ℕ) :
    Prefix original input (j+1) q' (countedLoopBump final 119140 119094 pc) := by
  let prepared:={NLALocalIterationLowNumeratorCompactionSetup.setupReady original j initial with pc:=0}
  have hs : Prefix original input j q prepared:=prefix_pc (setup_prefix hOld) 0
  have hCurrent : prepared.registers 64=sourceFlag original input ⟨j,hj⟩:=setup_flag hOld hj
  rcases h.chosen with ⟨rfl,hSign,hM,hI,hR⟩|⟨rfl,hSign,hPositive⟩
  · have hNone : ¬0 < sourceFlag original input ⟨j,hj⟩:=by rw [←hCurrent];exact hSign
    have hCopied:=copied_skip hs.copied hj hNone hM
    refine ⟨cache_bump h.cache pc,by omega,by have hh:=hOld.active_le;omega,hCopied,?_,?_,?_,?_⟩
    · intro a ha
      exact (congrFun hM a).trans (hs.source a ha)
    · intro a ha
      exact (congrFun hM a).trans (hs.memory a ha)
    · intro i hi
      exact (bump_outside final pc i hi).trans ((congrFun hI i).trans (hs.indices i hi))
    · intro i hi
      exact (congrFun hR i).trans (hs.registers i hi)
  · have hSign' : 0 < sourceFlag original input ⟨j,hj⟩:=by rw [←hCurrent];exact hSign
    have hq : q < original.indices 1:=lt_of_le_of_lt hOld.active_le hj
    have hCopied:=copied_positive hs hPositive hj hCurrent hSign'
    have hFrame:=NLALocalIterationLowNumeratorCompactionPositiveFrames.exact_frames hPositive
    refine ⟨cache_bump h.cache pc,by omega,by have hh:=hOld.active_le;omega,hCopied,?_,?_,?_,?_⟩
    · intro a ha
      exact (NLALocalIterationLowNumeratorCompactionPositiveFrames.source_prefix hPositive a ha).trans (hs.source a ha)
    · intro a ha
      exact (NLALocalIterationLowNumeratorCompactionPositiveFrames.arena_frame hPositive hq a ha).trans (hs.memory a ha)
    · intro i hi
      exact (bump_outside final pc i hi).trans ((hFrame.2.1 i hi).trans (hs.indices i hi))
    · intro i hi
      exact (hFrame.2.2.1 i (by omega)).trans (hs.registers i hi)

end NLALocalIterationLowNumeratorCompactionStep
end

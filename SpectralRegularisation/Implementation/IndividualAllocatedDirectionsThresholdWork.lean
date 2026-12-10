module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork

@[expose] public section

/-! Actual read-only theta scan followed by the literal sigma1 field.
No norm or Frobenius table is supplied by the caller. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualCoordinateAdjustment NLAIndividualCoordinateThreshold

theorem threshold_stage {initial current : MachineState} (h : Persistent initial current)
    (hn : 1 ≤ initial.indices 0) :
    ∃ final,ChainExecution [thresholdProgram,sigmaProgram] current (20*(initial.indices 0)^2+21) final ∧
      Persistent initial final ∧
      final.registers 190=threshold
        (readMatrix current.memory (current.indices 110001) (initial.indices 0))
        (readMatrix current.memory (current.indices 110002) (initial.indices 0)) ∧
      final.registers 191=1 ∧ 0 < final.registers 190 ∧ final.memory=current.memory := by
  have hN : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  obtain ⟨middle,he,hh,hpc,hTheta,hPositive,hMemory,hIndices,hReals⟩:=
    thresholdProgram_correct {current with pc:=0} rfl (by rw [hN];exact hn)
  change middle.registers 190=threshold
    (readMatrix current.memory (current.indices 110001) (current.indices 110000))
    (readMatrix current.memory (current.indices 110002) (current.indices 110000)) at hTheta
  rw [hN] at hTheta
  have hMiddle : Persistent initial middle :=
    (h.pc_transfer 0).threshold hIndices hMemory hReals
  let final : MachineState:={middle with pc:=1,registers:=Function.update middle.registers 191 1}
  have hSigma:=sigma_correct {middle with pc:=0} rfl
  refine ⟨final,?_,hMiddle.sigma 1,?_,?_,?_,hMemory⟩
  · have he' : execute thresholdProgram (20*(initial.indices 0)^2+18) {current with pc:=0}=some middle := by
      simpa only [hN] using he
    have hc : ChainExecution [thresholdProgram,sigmaProgram] current
        (20*(initial.indices 0)^2+18+1+(1+1+0)) final :=
      .cons _ _ current middle final _ _ he' hh
        (.cons _ [] middle final final 1 0 hSigma.1 hSigma.2 (.nil final))
    simpa only [show 20*(initial.indices 0)^2+18+1+(1+1+0)=20*(initial.indices 0)^2+21 by omega] using hc
  · change middle.registers 190=_
    exact hTheta
  · simp [final]
  · change 0 < middle.registers 190
    exact hPositive

end NLAIndividualAllocatedDirectionsExecution
end

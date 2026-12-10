module

public import SpectralRegularisation.Implementation.RootOldPoleInitialScalarProgramWork

@[expose] public section

/-! Opaque meaning composition of the four actual scalar-stage results.
These intermediate results are constructed by execution in the next module;
the whole raw caller does not assume any scalar table, trace or norm oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialScalar
open DeterministicSpectralRegularisation

theorem eta_after_scale {initial scaled : MachineState}
    (h : NLARootOldPoleScaleExecution.Result initial scaled) :
    NLARootOldPoleEtaMinimum.eta {scaled with pc:=0}=NLARootOldPoleEtaMinimum.eta initial := by
  unfold NLARootOldPoleEtaMinimum.eta
  rw [h.indices 0 (by decide) (by decide),h.indices 91010 (by decide) (by decide),
    h.reals 90000 (by decide) (by decide)]

theorem paperG0_after_eta {initial scaled radius : MachineState}
    (hS : NLARootOldPoleScaleExecution.Result initial scaled)
    (hE : NLARootOldPoleEtaMinimum.Result {scaled with pc:=0} radius) :
    NLARootOldPoleParameterExecution.paperG0 {radius with pc:=0}=
      NLARootOldPoleParameterExecution.paperG0 initial := by
  have hn:radius.indices 0=initial.indices 0 :=
    (congrFun hE.indices 0).trans (hS.indices 0 (by decide) (by decide))
  have hd:radius.registers 90000=initial.registers 90000 :=
    (hE.reals 90000 (by decide) (by decide)).trans (hS.reals 90000 (by decide) (by decide))
  unfold NLARootOldPoleParameterExecution.paperG0
  dsimp only
  rw [hn,hd]

theorem result_from_stages {initial scaled radius parameters : MachineState}
    (hS : NLARootOldPoleScaleExecution.Result initial scaled)
    (hE : NLARootOldPoleEtaMinimum.Result {scaled with pc:=0} radius)
    (hP : NLARootOldPoleParameterExecution.Result {radius with pc:=0} parameters) :
    Result initial (NLARootOldPoleSigmaProgram.computed {parameters with pc:=0}) := by
  have hN:radius.indices 0=initial.indices 0 :=
    (congrFun hE.indices 0).trans (hS.indices 0 (by decide) (by decide))
  have hRadiusInput:scaled.registers 106180=initial.registers 106180 :=
    hS.reals 106180 (by decide) (by decide)
  have hEta:=eta_after_scale hS
  have hPKeep : ∀ i,i∈[106180,106102,106103,106175,106120] →
      parameters.registers i=radius.registers i := by
    intro i hi
    exact hP.reals i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
  have hEtaP:parameters.registers 106175=NLARootOldPoleEtaMinimum.eta initial :=
    (hPKeep 106175 (by simp)).trans (hE.eta_value.trans hEta)
  have hHP:parameters.registers 106120=
      min (initial.registers 106180) (NLARootOldPoleEtaMinimum.eta initial) := by
    rw [hPKeep 106120 (by simp),hE.h_value,hRadiusInput,hEta]
  have hGP:parameters.registers 106121=NLARootOldPoleParameterExecution.paperG0 initial :=
    hP.lower_bound.trans (paperG0_after_eta hS hE)
  have hPower:parameters.registers 106122=
      (8:ℝ)^(parameters.indices 106000*(parameters.indices 106000-1)) := by
    rw [hP.cached_dimension]
    exact hP.circle_power
  rcases NLARootOldPoleSigmaProgram.computed_frame {parameters with pc:=0} with
    ⟨hMemory,hIndices,hH,hG,hPow,hOther⟩
  have hV : Values initial (NLARootOldPoleSigmaProgram.computed {parameters with pc:=0}) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (hOther 106180 (Or.inr (by decide))).trans
        ((hPKeep 106180 (by simp)).trans ((hE.reals 106180 (by decide) (by decide)).trans hRadiusInput))
    · exact (hOther 106102 (Or.inl (by decide))).trans
        ((hPKeep 106102 (by simp)).trans
          ((hE.reals 106102 (by decide) (by decide)).trans hS.right_scale))
    · exact (hOther 106103 (Or.inl (by decide))).trans
        ((hPKeep 106103 (by simp)).trans
          ((hE.reals 106103 (by decide) (by decide)).trans hS.left_scale))
    · exact (hOther 106175 (Or.inr (by decide))).trans hEtaP
    · rw [hH,hHP,(hOther 106175 (Or.inr (by decide))).trans hEtaP]
    · rw [hH,hPKeep 106120 (by simp)]
      exact hE.h_positive
    · rw [hH,hPKeep 106120 (by simp),←hRadiusInput]
      exact hE.h_le_r
    · rw [hH,hPKeep 106120 (by simp),(hOther 106175 (Or.inr (by decide))).trans hEtaP,←hEta]
      exact hE.h_le_eta
    · exact hG.trans hGP
    · exact hPow.trans (by simpa only [hN] using hP.circle_power)
    · rw [NLARootOldPoleSigmaProgram.computed_sigma {parameters with pc:=0} hPower,
        hP.cached_dimension,hN,hH,hG]
  refine ⟨hV,?_,?_,?_,?_⟩
  · exact (congrFun hIndices 0).trans (hP.dimension.trans hN)
  · exact hMemory.trans (hP.memory.trans (hE.memory.trans hS.memory))
  · intro i hi h590 h106
    exact (congrFun hIndices i).trans
      ((hP.indices i hi h106).trans ((congrFun hE.indices i).trans (hS.indices i h590 h106)))
  · intro i hi h106
    exact (hOther i (by omega)).trans
      ((hP.reals i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((hE.reals i (by omega) (by omega)).trans (hS.reals i (by omega) (by omega))))

end NLARootOldPoleInitialScalar
end

module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientAlgebraWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientInvariantWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStepsWork

@[expose] public section

/-! The finished raw loop derives every Result field, including the
true trace and coefficient, from the accumulated sum and actual words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation Matrix

theorem finished_result {initial s : MachineState} (h : Outer initial (order initial) s) :
    Result initial (finished s) := by
  have hTrace : outerValue s=Matrix.trace ((matrix initial)ᴴ*direction initial) :=
    h.value.trans (outerSum_trace initial)
  have hf:=h.toStable.toFrame.trans (finished_frame s)
  refine ⟨?_,?_,?_,?_,hf.memory,hf.indices,hf.registers⟩
  · simpa [finished,snapshot,updates] using h.nu_value
  · simpa [finished,snapshot,updates] using h.scale_value
  · simpa [outerValue,finished,snapshot,updates] using hTrace
  · rw [finished_output,h.scale_value,hTrace]
    rfl

end NLARootDirectPenaltyCoefficient
end

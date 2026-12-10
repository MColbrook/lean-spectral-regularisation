module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoreWork

@[expose] public section

/-! Composition of constructed actual kernel traces. This is a generic
zero-credit compiler helper; no successful trace becomes a raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorTraceAppend
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem append {left right : List Program} {initial middle final : MachineState} {lt rt : ℕ}
    (hl : ChainExecution left initial lt middle) (hr : ChainExecution right middle rt final) :
    ChainExecution (left++right) initial (lt+rt) final := by
  induction hl with
  | nil s => simpa only [List.nil_append,Nat.zero_add] using hr
  | cons source rest input mid output ticks tailTicks first halted tail ih =>
    have h:=ChainExecution.cons source (rest++right) input mid final ticks (tailTicks+rt)
      first halted (ih hr)
    simpa only [List.cons_append,Nat.add_assoc] using h

end NLALocalIterationLowNumeratorTraceAppend
end

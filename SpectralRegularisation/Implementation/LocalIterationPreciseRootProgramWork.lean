module

public import SpectralRegularisation.Implementation.LocalIterationRootGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationCharpolyRootExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPreciseRootProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLALocalIterationRootGeometry

def sources : List Program := [
  NLALocalIterationRootPrecisionProgram.precisionProgram,
  NLALocalIterationCharpolyRootProgram.charpolyRootProgram]

def size : ℕ := (sources.map List.length).sum
def rootProgram : Program := chainCode sources 0 size++[.halt]

def timeBudget (s : MachineState) : ℝ :=
  NLALocalIterationCharpolyRootProgram.timeBudget (prepared s)+15

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted rootProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,rootProgram,hp] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute rootProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (NLALocalIterationRootPrecisionProgram.precisionProgram :: _) ≠ []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationPreciseRootProgram
end

module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSLoopWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSInitialWork

@[expose] public section

/-! One fixed raw padded GS producer: construct its arena and invariant,
then execute the complete original-column loop. Rank compaction and the
final compact U/H/flag return remain separate actual stages. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPaddedGSProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def sources : List Program := [NLALocalIterationLowNumeratorInitializationProgram.initializeProgram,
  NLALocalIterationLowNumeratorGSBodyProgram.loopProgram]
def size : ℕ := (sources.map List.length).sum
def paddedProgram : Program := chainCode sources 0 size++[.halt]
def clock (d r : ℕ) : ℕ := NLALocalIterationLowNumeratorInitializationProgram.clock d r+
  r*(NLALocalIterationLowNumeratorGSBodyProgram.clock d r+2)+3

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted paddedProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,paddedProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute paddedProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (NLALocalIterationLowNumeratorInitializationProgram.initializeProgram :: _)≠[];intro h;cases h)
    initial final ticks hp he

end NLALocalIterationLowNumeratorPaddedGSProgram
end

module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Linear conjugation into a late temporary followed by an ordinary
copy to the requested earlier destination. Both source and destination
may overlap each other; the temporary is separate from each. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorConjugateCopyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [.literal 119090 0]
def conjugateAssignments : List Assignment := [
  .add 116060 119050 119090,.add 116061 119051 119090,.add 116062 119052 119090,
  .literal 116070 0,.literal 116090 0,.literal 116091 1,.literal 116092 2]
def copyAssignments : List Assignment := [
  .add 0 119050 119090,.add 15 119052 119090,.add 16 119053 119090]
def sources : List Program := [program initialAssignments,program conjugateAssignments,
  NLALocalIterationMixedMomentConjugateData.conjugateProgram,program copyAssignments,NLAComplexArrayCopy.copyProgram]
def size : ℕ := (sources.map List.length).sum
def conjugateCopyProgram : Program := chainCode sources 0 size++[.halt]
def clock (count : ℕ) : ℕ := 49*count+33

theorem assignment_lengths : initialAssignments.length=1 ∧ conjugateAssignments.length=7 ∧ copyAssignments.length=3 := ⟨rfl,rfl,rfl⟩

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted conjugateCopyProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,conjugateCopyProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute conjugateCopyProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program initialAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowNumeratorConjugateCopyProgram
end

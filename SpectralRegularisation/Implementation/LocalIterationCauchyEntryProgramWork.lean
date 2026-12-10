module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetExecutionWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork

@[expose] public section

/-! A reusable actual rectangular-entry body. Runtime row/column counters
select contiguous Sᴴ and Qᵀ rows. The proved scalar Cauchy program computes
all query values and derivatives, then two actual copy calls place them
in reserved entry-major output intervals. No runtime index division. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Nat112600=n,601=r,602=s,603=m,604=poles,605=Qᵀ,
606=Sᴴ,607=queries,608=arena,609=value target,610=derivative target,
611=left row,612=right row. Temporary112620..112699. -/
def scalarAssignments : List Assignment := [
  .literal 112699 0,.literal 112698 2,
  .add 0 112600 112699,.add 1 112603 112699,.add 15 112604 112699,
  .mul 16 112600 112611,.mul 16 16 112698,.add 16 16 112606,
  .mul 17 112600 112612,.mul 17 17 112698,.add 17 17 112605,
  .add 18 112607 112699,.add 31 112608 112699]
def valueCopyAssignments : List Assignment := [
  .add 112620 16 112699,.add 112621 17 112699,
  .add 0 112603 112699,.add 16 112609 112699]
def derivativeCopyAssignments : List Assignment := [
  .add 0 112603 112699,.add 15 112620 112699,.add 16 112610 112699]
def returnAssignments : List Assignment := [.add 17 112621 112699]
def sources : List Program := [program scalarAssignments,
  NLALocalIterationScalarCauchyJetProgram.cauchyJetProgram,
  program valueCopyAssignments,NLAComplexArrayCopy.copyProgram,
  program derivativeCopyAssignments,NLAComplexArrayCopy.copyProgram,program returnAssignments]
def size : ℕ := (sources.map List.length).sum
def entryProgram : Program := chainCode sources 0 size++[.halt]
def clock (n m : ℕ) : ℕ := NLALocalIterationScalarCauchyJetProgram.clock n m+24*m+60

theorem charged_metadata : scalarAssignments.length+valueCopyAssignments.length+
    derivativeCopyAssignments.length+returnAssignments.length+sources.length=28 := rfl
theorem program_halted (t : MachineState) (hp : t.pc=size) : Halted entryProgram t := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  have hl : (chainCode sources 0 size).length=size:=chainCode_length _ _ _
  rw [hl] at h
  simpa only [Halted,entryProgram,hp] using h
theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute entryProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (program scalarAssignments :: _)  ≠  []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationCauchyEntryProgram
end


module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetDataWork

@[expose] public section

/-! Two actual ordinary transposes turn entry-major J/J-prime tables into
contiguous query-major small matrices. Persistent113000..113099 metadata
is preserved; private setup uses only113100..113199. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyPointProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Input0=m,1=s,2=r,15=J,16=Jprime,31=frontier. -/
def saveAssignments : List Assignment := [
  .literal 113109 0,.literal 113110 2,
  .add 113100 0 113109,.add 113101 1 113109,.add 113102 2 113109,
  .add 113103 15 113109,.add 113104 16 113109,.add 113105 31 113109,
  .mul 113111 113101 113102,.mul 113113 113111 113100,
  .mul 113112 113113 113110,.mul 113114 113100 113110,
  .add 113106 113105 113114,.add 113107 113106 113112,
  .add 113108 113107 113112,
  .add 3200 113111 113109,.add 3201 113100 113109,
  .add 3202 113103 113109,.add 3203 113106 113109]
def secondAssignments : List Assignment := [
  .add 3200 113111 113109,.add 3201 113100 113109,
  .add 3202 113104 113109,.add 3203 113107 113109]
def returnAssignments : List Assignment := [
  .add 0 113100 113109,.add 1 113101 113109,.add 2 113102 113109,
  .add 15 113106 113109,.add 16 113107 113109,
  .add 17 113108 113109,.add 31 113108 113109]
def sources : List Program := [program saveAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,program secondAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,program returnAssignments]
def size : ℕ := (sources.map List.length).sum
def pointProgram : Program := chainCode sources 0 size++[.halt]
def entries (r s : ℕ) : ℕ := s*r
def valueBase (m B : ℕ) : ℕ := B+2*m
def derivativeBase (m r s B : ℕ) : ℕ := valueBase m B+2*entries r s*m
def finalEnd (m r s B : ℕ) : ℕ := derivativeBase m r s B+2*entries r s*m
def clock (m r s : ℕ) : ℕ :=
  2*NLAOrdinaryRectangularTransposeProgram.transposeClock (entries r s) m+35

theorem metadata_lengths :
    saveAssignments.length+secondAssignments.length+returnAssignments.length+sources.length=35 := rfl
theorem program_halted (t : MachineState) (hp : t.pc=size) : Halted pointProgram t := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  have hl : (chainCode sources 0 size).length=size:=chainCode_length _ _ _
  rw [hl] at h
  simpa only [Halted,pointProgram,hp] using h
theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute pointProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (_ :: _) ≠ []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationCauchyPointProgram
end


module

public import SpectralRegularisation.Implementation.RectangularTransposeRootWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual preparation of contiguous Sᴴ and Qᵀ rows for independently
dimensioned rectangular Cauchy matrices. The existing square-padded
conjugate transpose is reused with its full quadratic cost; the ordinary
transpose uses its existing linear word-count cost. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyWeightsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Raw ABI: 0=n, 1=r, 2=s, 15=poles, 16=Q, 17=S,
18=queries, 19=query count, 31=frontier. Private Nat112400..112499. -/
def saveAssignments : List Assignment := [
  .literal 112409 0,.literal 112410 2,
  .add 112400 0 112409,.add 112401 1 112409,.add 112402 2 112409,
  .add 112403 15 112409,.add 112404 16 112409,.add 112405 17 112409,
  .add 112406 18 112409,.add 112407 19 112409,.add 112408 31 112409,
  .mul 112411 112400 112402,.mul 112411 112411 112410,
  .add 112411 112411 112405,.add 112411 112411 112408,
  .add 112414 112400 112402,.mul 112414 112414 112414,
  .mul 112414 112414 112410,.mul 112414 112414 112410,
  .add 112411 112411 112414,
  .mul 112412 112401 112410,.add 112412 112412 112411,
  .mul 112413 112400 112401,.mul 112413 112413 112410,
  .add 112413 112413 112412,
  .add 1500 112400 112409,.add 1501 112402 112409,
  .add 1502 112405 112409,.add 1503 112408 112409]

def transposeAssignments : List Assignment := [
  .add 3200 112400 112409,.add 3201 112401 112409,
  .add 3202 112404 112409,.add 3203 112412 112409]

def returnAssignments : List Assignment := [
  .add 0 112400 112409,.add 1 112401 112409,.add 2 112402 112409,
  .add 15 112403 112409,.add 16 112412 112409,.add 17 112408 112409,
  .add 18 112406 112409,.add 19 112407 112409,.add 31 112413 112409]

def sources : List Program := [program saveAssignments,
  NLARectangularConjugateTranspose.transposeProgram,
  program transposeAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program returnAssignments]
def size : ℕ := (sources.map List.length).sum
def weightsProgram : Program := chainCode sources 0 size++[.halt]

def conjugateEnd (n s S B : ℕ) : ℕ :=
  NLARectangularConjugateTranspose.workspaceEnd n s S B
def rightBase (n r s S B : ℕ) : ℕ := conjugateEnd n s S B+2*r
def finalEnd (n r s S B : ℕ) : ℕ := rightBase n r s S B+2*n*r
def clock (n r s : ℕ) : ℕ :=
  80*(n+s+1)^2+NLAOrdinaryRectangularTransposeProgram.transposeClock n r+47

theorem charged_metadata :
    saveAssignments.length+transposeAssignments.length+returnAssignments.length+sources.length=47 := rfl

theorem program_halted (t : MachineState) (hp : t.pc=size) : Halted weightsProgram t := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  have hl : (chainCode sources 0 size).length=size:=chainCode_length _ _ _
  rw [hl] at h
  simpa only [Halted,weightsProgram,hp] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute weightsProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (program saveAssignments :: _) ≠ []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationCauchyWeightsProgram
end


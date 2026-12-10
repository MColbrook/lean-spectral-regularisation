module

public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorAllocationWork
public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetLogWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyDerivativeAlgebraWork
public import SpectralRegularisation.Implementation.LocalIterationComplexBinaryAllocationWork

@[expose] public section

/-! Fixed actual scalar J/J' consumer. Raw ABI:0=pole count,1=query
count,15=poles,16=left weights,17=right weights,18=queries,31=frontier.
The weighted numerator/product, two arbitrary-query polynomial jets and
six append-allocated field-array operations are all actual code. Only
112000..112199 is caller cache; the binary wrapper uses112200..112299.
This file defines code, layouts and its intended full result; construction
of the nineteen-stage execution is a separate proof obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationComplexBinaryKernel (Operation)

def saveAssignments : List Assignment := [
  .literal 112090 0,.literal 112092 2,
  .add 112000 0 112090,.add 112001 1 112090,.add 112015 15 112090,
  .add 112016 16 112090,.add 112017 17 112090,.add 112018 18 112090,
  .add 112031 31 112090,
  .add 42100 112000 112090,.add 42101 112015 112090,
  .add 42102 112016 112090,.add 42103 112017 112090,.add 42104 112031 112090]

def numeratorJetAssignments : List Assignment := [
  .add 112010 3114 112090,.add 112011 3115 112090,
  .add 112012 3116 112090,.add 112013 3120 112090,
  .add 0 112010 112090,.add 1 112001 112090,.add 15 112012 112090,
  .add 16 112018 112090,.add 17 112013 112090]

def denominatorJetAssignments : List Assignment := [
  .add 112020 15 112090,.add 112021 16 112090,
  .add 0 112010 112090,.add 1 112001 112090,.add 15 112011 112090,
  .add 16 112018 112090]

def firstProductAssignments : List Assignment := [
  .add 112022 15 112090,.add 112023 16 112090,.add 112024 17 112090,
  .add 0 112001 112090,.add 15 112021 112090,.add 16 112022 112090,
  .add 17 112024 112090]

def secondProductAssignments : List Assignment := [
  .add 112025 15 112090,.add 0 112001 112090,
  .add 15 112020 112090,.add 16 112023 112090]

def differenceAssignments : List Assignment := [
  .add 112026 15 112090,.add 0 112001 112090,
  .add 15 112025 112090,.add 16 112026 112090]

def squareAssignments : List Assignment := [
  .add 112027 15 112090,.add 0 112001 112090,
  .add 15 112022 112090,.add 16 112022 112090]

def derivativeDivideAssignments : List Assignment := [
  .add 112028 15 112090,.add 0 112001 112090,
  .add 15 112027 112090,.add 16 112028 112090]

def valueDivideAssignments : List Assignment := [
  .add 112029 15 112090,.add 0 112001 112090,
  .add 15 112020 112090,.add 16 112022 112090]

def returnAssignments : List Assignment := [.add 16 112029 112090]

def sources : List Program := [program saveAssignments,
  NLAFFTClientScalarCauchyNumeratorProgram.rootProgram 32,
  program numeratorJetAssignments,NLALocalIterationPolynomialJetProgram.jetProgram,
  program denominatorJetAssignments,NLALocalIterationPolynomialJetProgram.jetProgram,
  program firstProductAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .product,
  program secondProductAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .product,
  program differenceAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .difference,
  program squareAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .product,
  program derivativeDivideAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .quotient,
  program valueDivideAssignments,NLALocalIterationComplexBinaryAllocation.binaryProgram .quotient,
  program returnAssignments]

def size : ℕ := (sources.map List.length).sum
def cauchyJetProgram : Program := chainCode sources 0 size++[.halt]

def capacity (n : ℕ) : ℕ := 2^Nat.clog 2 n+1
def numeratorEnd (n B : ℕ) : ℕ := NLAFFTClientScalarCauchyNumeratorSetup.endAddress 32 n B
def firstJetEnd (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.finalEnd (capacity n) m (numeratorEnd n B)
def secondJetEnd (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.finalEnd (capacity n) m (firstJetEnd n m B)
def valueBase (n m B : ℕ) : ℕ := secondJetEnd n m B+10*m
def derivativeBase (n m B : ℕ) : ℕ := secondJetEnd n m B+8*m
def finalEnd (n m B : ℕ) : ℕ := secondJetEnd n m B+12*m

def clock (n m : ℕ) : ℕ :=
  26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 n+25+
  2*NLALocalIterationPolynomialJetProgram.clock (capacity n) m+158*m+212

theorem charged_metadata : saveAssignments.length+numeratorJetAssignments.length+
    denominatorJetAssignments.length+firstProductAssignments.length+
    secondProductAssignments.length+differenceAssignments.length+squareAssignments.length+
    derivativeDivideAssignments.length+valueDivideAssignments.length+returnAssignments.length+
    sources.length=76 := rfl

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted cauchyJetProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  have hLength : (chainCode sources 0 size).length=size:=chainCode_length _ _ _
  rw [hLength] at h
  simpa only [Halted,cauchyJetProgram,hp] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute cauchyJetProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (program saveAssignments :: _) ≠ []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationScalarCauchyJetProgram
end

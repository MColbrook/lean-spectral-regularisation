module

public import SpectralRegularisation.Implementation.PolynomialDerivativeProgramWork
public import SpectralRegularisation.Implementation.FFTClientMultipointAllocationResultWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One fixed ordinary program evaluates a stored polynomial and its
derivative at arbitrary stored complex queries. The radix32 FFT backend,
the derivative code and their exact allocation/clock results are reused
with attribution. Zero counts and repeated queries remain in the domain.
Every pointer and both coefficient counts are computed by charged Nat
instructions. This file defines code and clocks; execution is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPolynomialJetProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def cacheAssignments : List Assignment := [
  .literal 99090 0,.literal 99091 1,.literal 99092 2,.literal 99093 (134*32+24),
  .add 99000 0 99090,.add 99001 1 99090,.add 99015 15 99090,
  .add 99016 16 99090,.add 99017 17 99090,
  .sub 99002 99000 99091,.mul 99003 99092 99002,.add 99019 99017 99003,
  .add 16 99017 99090]

def firstAssignments : List Assignment := [
  .add 0 99000 99090,.add 1 99001 99090,.add 15 99015 99090,
  .add 16 99016 99090,.add 17 99019 99090]

def secondAssignments : List Assignment := [
  .add 99020 2636 99090,.add 99004 99000 2605,.add 99005 99004 99092,
  .mul 99006 99093 99005,.add 99021 2616 99006,
  .add 0 99002 99090,.add 1 99001 99090,.add 15 99017 99090,
  .add 16 99016 99090,.add 17 99021 99090]

def returnAssignments : List Assignment := [
  .add 99022 2636 99090,.add 99007 99002 2605,.add 99008 99007 99092,
  .mul 99009 99093 99008,.add 99023 2616 99009,
  .add 0 99001 99090,.add 15 99020 99090,.add 16 99022 99090,
  .add 17 99023 99090]

def sources : List Program := [program cacheAssignments,
  NLAPolynomialDerivativeMachine.derivativeProgram,program firstAssignments,
  NLAFFTClientPolynomialMultipointProgram.rootProgram 32,program secondAssignments,
  NLAFFTClientPolynomialMultipointProgram.rootProgram 32,program returnAssignments]

def size : ℕ := (sources.map List.length).sum
def jetProgram : Program := chainCode sources 0 size++[.halt]

def derivativeEnd (N B : ℕ) : ℕ := B+2*(N-1)
def firstEnd (N m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd 32 N m (derivativeEnd N B)
def finalEnd (N m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd 32 (N-1) m (firstEnd N m B)
def valueBase (N m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase 32 m (derivativeEnd N B)
def derivativeBase (N m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase 32 m (firstEnd N m B)

def clock (N m : ℕ) : ℕ := 13*(N-1)+
  NLAFFTClientPolynomialMultipointExecution.multipointClock 32 N m+
  NLAFFTClientPolynomialMultipointExecution.multipointClock 32 (N-1) m+52

theorem charged_metadata : cacheAssignments.length+firstAssignments.length+
    secondAssignments.length+returnAssignments.length+sources.length=44 := rfl

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted jetProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,jetProgram,hp] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution sources initial ticks final) :
    execute jetProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (program cacheAssignments :: _) ≠ []
    intro h
    cases h) initial final ticks hp h

end NLALocalIterationPolynomialJetProgram
end

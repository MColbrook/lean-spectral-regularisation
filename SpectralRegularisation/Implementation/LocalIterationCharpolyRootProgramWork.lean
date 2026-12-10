module

/- One fixed local-iteration charpoly/root pipeline.
Raw ABI: Nat0=n,Nat1=k,15=lambda,16=coreK,17=leftL,18=rightR,
19=X0,20=W0,21=currentB,31=live frontier,4500=requested precision.
Reference metadata and REAL89 are cached by executed ordinary instructions.
No dimension, pointer, precision, root, trace or polynomial enters the code. -/
public import SpectralRegularisation.Implementation.LocalIterationStoredReferenceWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCharpolyLogExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCharpolyRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationStoredReference

def saveRealProgram : Program := [.copy 97089 89 1,.halt]
def restoreRealProgram : Program := [.copy 89 97089 1,.halt]

def savedReal (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 97089 (s.registers 89)}

def restoredReal (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 89 (s.registers 97089)}

def saveAssignments : List Assignment := [
  .literal 96090 0,.add 96000 0 96090,.add 96001 1 96090,
  .add 96015 15 96090,.add 96016 16 96090,.add 96017 17 96090,
  .add 96018 18 96090,.add 96019 19 96090,.add 96020 20 96090,
  .add 96021 21 96090,.add 96022 22 96090,.add 96023 23 96090,
  .add 96024 24 96090,.add 96025 25 96090,.add 96026 26 96090,
  .add 96027 27 96090,.add 96028 28 96090,.add 96029 29 96090,
  .add 96030 30 96090,.add 96031 31 96090,.add 96045 4500 96090,
  .add 47600 96000 96090,.add 47601 96001 96090,.add 47602 96015 96090,
  .add 47603 96016 96090,.add 47604 96017 96090,.add 47605 96018 96090,
  .add 47606 96031 96090]

def rootSetupAssignments : List Assignment := [
  .add 96080 15 96090,.add 96082 16 96090,
  .add 0 96000 96090,.add 26 96080 96090,
  .add 31 96082 96090,.add 4500 96045 96090]

def restoreAssignments : List Assignment := [
  .add 0 96000 96090,.add 1 96001 96090,
  .add 15 96015 96090,.add 16 96016 96090,.add 17 96017 96090,
  .add 18 96018 96090,.add 19 96019 96090,.add 20 96020 96090,
  .add 21 96021 96090,.add 22 96022 96090,.add 23 96023 96090,
  .add 24 96024 96090,.add 25 96025 96090,.add 26 96026 96090,
  .add 27 96027 96090,.add 28 96028 96090,.add 29 96029 96090,
  .add 30 96030 96090,.add 4500 96045 96090,
  .add 96081 91051 96090,.add 96083 31 96090]

def sources : List Program := [
  saveRealProgram,program saveAssignments,
  NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram 32,
  program rootSetupAssignments,NLARootSeedNormalizedRootProgram.seedRootProgram,
  program restoreAssignments,restoreRealProgram]

def size : ℕ := (sources.map List.length).sum
def charpolyRootProgram : Program := chainCode sources 0 size ++ [.halt]

def rootArena (s : MachineState) : ℕ :=
  NLARootCirclePreparationProgram.workspaceEnd 2 (order s) (frontier s+2*(order s+1))

def timeBudget (s : MachineState) : ℝ :=
  (NLAFFTClientReferencePencilLog.interpolationBound (order s) (width s):ℝ)+
  (NLARootCirclePreparationExecution.preparationClock 2 (order s):ℝ)+
  NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight (order s)*
    (NLARootRecursionLogSize.inputLog (order s) (bits s) (rootArena s):ℝ)^12+
  11*(order s:ℝ)+77+64

theorem saveReal_correct (s : MachineState) (hp : s.pc=0) :
    execute saveRealProgram 1 s=some (savedReal s) ∧ Halted saveRealProgram (savedReal s) := by
  constructor
  · simp [execute,step,saveRealProgram,savedReal,hp]
  · rfl

theorem restoreReal_correct (s : MachineState) (hp : s.pc=0) :
    execute restoreRealProgram 1 s=some (restoredReal s) ∧ Halted restoreRealProgram (restoredReal s) := by
  constructor
  · simp [execute,step,restoreRealProgram,restoredReal,hp]
  · rfl

theorem lengths :
    saveAssignments.length=28 ∧ rootSetupAssignments.length=6 ∧ restoreAssignments.length=21 ∧
      sources.length=7 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem overhead :
    saveAssignments.length+rootSetupAssignments.length+restoreAssignments.length+2+sources.length=64 := rfl

theorem compiled_length : (chainCode sources 0 size).length=size := by
  exact chainCode_length sources 0 size

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted charpolyRootProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,charpolyRootProgram,hp] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (hTrace : ChainExecution sources initial ticks final) :
    execute charpolyRootProgram ticks initial=some {final with pc:=size} := by
  exact NLARootChargedChainEndpoint.chain_executes sources size (by
    change (saveRealProgram :: _) ≠ []; intro h; cases h) initial final ticks hp hTrace

end NLALocalIterationCharpolyRootProgram
end


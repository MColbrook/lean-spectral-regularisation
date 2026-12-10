module

public import SpectralRegularisation.Implementation.RootChildNormalizationWork
public import SpectralRegularisation.Implementation.RootRecursiveTimedWork
public import SpectralRegularisation.Implementation.GeometricCoefficientScaleExecutionWork

@[expose] public section

/-! One fixed physical pipeline for characteristic normalization, recursive
root computation, and rescaling the actual complex output words. All low
matrix metadata are cached in natural registers before the root solver.
The subsequent correctness theorem supplies each execution internally.
Reuses checked normalization, root, scaler and charged-chain compilation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 93090 0,
  .add 93000 0 93090,
  .add 93015 15 93090,
  .add 93016 16 93090,
  .add 93017 17 93090,
  .add 93018 18 93090,
  .add 93019 19 93090,
  .add 93020 20 93090,
  .add 93021 21 93090,
  .add 93022 22 93090,
  .add 93023 23 93090,
  .add 93024 24 93090,
  .add 93025 25 93090,
  .add 93026 26 93090,
  .add 93027 27 93090,
  .add 93028 28 93090,
  .add 93029 29 93090,
  .add 93030 30 93090,
  .add 93031 31 93090,
  .add 93045 4500 93090,.add 15 26 93090,.add 17 31 93090]

def restoreAssignments : List Assignment := [
  .add 0 93000 93090,
  .add 15 93015 93090,
  .add 16 93016 93090,
  .add 17 93017 93090,
  .add 18 93018 93090,
  .add 19 93019 93090,
  .add 20 93020 93090,
  .add 21 93021 93090,
  .add 22 93022 93090,
  .add 23 93023 93090,
  .add 24 93024 93090,
  .add 25 93025 93090,
  .add 26 93026 93090,
  .add 27 93027 93090,
  .add 28 93028 93090,
  .add 29 93029 93090,
  .add 30 93030 93090,
  .add 31 93041 93090,.add 91051 93040 93090,.add 4500 93045 93090]

def scaleSetupProgram : Program := [
  .indexAdd 0 93000 93090 1,.indexAdd 15 19 93090 2,
  .indexAdd 93040 19 93090 3,.indexAdd 93041 20 93090 4,
  .literal 8 2 5,.literal 9 1 6,.halt]

def scaleReady (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update
      (Function.update (Function.update s.indices 0 (s.indices 93000+s.indices 93090))
        15 (s.indices 19+s.indices 93090))
      93040 (s.indices 19+s.indices 93090)) 93041 (s.indices 20+s.indices 93090)
    registers := Function.update (Function.update s.registers 8 2) 9 1}

def sources : List Program := [
  program saveAssignments,NLARootChildNormalization.normalizationProgram 2,
  NLARootRecursiveInitializedTop.rootProgram,scaleSetupProgram,
  NLAGeometricCoefficientScaleMachine.scaleProgram,program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def seedRootProgram : Program := chainCode sources 0 size ++ [.halt]

theorem save_length : saveAssignments.length=22 := rfl
theorem restore_length : restoreAssignments.length=20 := rfl

theorem scaleSetup_correct (s : MachineState) (hp : s.pc=0) :
    execute scaleSetupProgram 6 s=some (scaleReady s) ∧
      Halted scaleSetupProgram (scaleReady s) := by
  constructor
  · simp [execute,step,scaleSetupProgram,scaleReady,hp]
  · rfl

theorem scaleReady_values (s : MachineState) (hz : s.indices 93090=0) :
    (scaleReady s).indices 0=s.indices 93000 ∧
      (scaleReady s).indices 15=s.indices 19 ∧
      (scaleReady s).indices 93040=s.indices 19 ∧
      (scaleReady s).indices 93041=s.indices 20 ∧
      (scaleReady s).registers 8=2 ∧ (scaleReady s).registers 9=1 := by
  simp [scaleReady,hz]

theorem scaleReady_frames (s : MachineState) :
    (scaleReady s).memory=s.memory ∧
      (∀ i,i ≠ 0 → i ≠ 15 → i ≠ 93040 → i ≠ 93041 → (scaleReady s).indices i=s.indices i) ∧
      (∀ i,i ≠ 8 → i ≠ 9 → (scaleReady s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h0 h15 h40 h41
    simp [scaleReady,h0,h15,h40,h41]
  · intro i h8 h9
    simp [scaleReady,h8,h9]

theorem save_values (s : MachineState) :
    (run saveAssignments s).indices 0=s.indices 0 ∧
      (run saveAssignments s).indices 15=s.indices 26 ∧
      (run saveAssignments s).indices 17=s.indices 31 ∧
      (run saveAssignments s).indices 93000=s.indices 0 ∧
      (run saveAssignments s).indices 93031=s.indices 31 ∧
      (run saveAssignments s).indices 93045=s.indices 4500 ∧
      (run saveAssignments s).indices 93090=0 := by
  simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) :
    (run saveAssignments s).indices (93000+i)=s.indices i := by
  interval_cases i <;> simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_high_frame (s : MachineState) (i : ℕ) (hi : 40000 ≤ i)
    (hout : i < 93000 ∨ 93100 ≤ i) : (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [saveAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem restore_values (s : MachineState) (hz : s.indices 93090=0) :
    (run restoreAssignments s).indices 0=s.indices 93000 ∧
      (run restoreAssignments s).indices 31=s.indices 93041 ∧
      (run restoreAssignments s).indices 91051=s.indices 93040 ∧
      (run restoreAssignments s).indices 4500=s.indices 93045 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,hz]

theorem restore_metadata (s : MachineState) (hz : s.indices 93090=0)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) :
    (run restoreAssignments s).indices i=s.indices (93000+i) := by
  interval_cases i <;> simp [restoreAssignments,run,applyAssignment,destination,value,hz]

theorem restore_high_frame (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) (hout : i ≠ 91051) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [restoreAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem compiled_length : (chainCode sources 0 size).length=size := by
  exact chainCode_length sources 0 size

theorem seedRootProgram_halted (s : MachineState) (hp : s.pc=size) : Halted seedRootProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,seedRootProgram,hp] using h

end NLARootSeedNormalizedRootProgram
end

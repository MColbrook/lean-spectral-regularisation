module

public import SpectralRegularisation.Implementation.BrentKungBlockProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungBlockSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram

def tileWords (k : ℕ) : ℕ := (k*k)*2
def leftPointer (k arena : ℕ) : ℕ := arena+tileWords k
def rightPointer (k arena : ℕ) : ℕ := leftPointer k arena+tileWords k
def productPointer (k arena : ℕ) : ℕ := rightPointer k arena+tileWords k
def workspaceEnd (backend : UniformBackend) (k arena : ℕ) : ℕ :=
  arena+arenaCoefficient backend*(k*k)

def prepared (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) : MachineState :=
  callResult backend b next (run assignments {s with pc := 0})

theorem setup_execute (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (hb : b<18) (hBlock : block backend b=call backend b next (program assignments))
    (s : MachineState) (hpc : s.pc=address backend b) :
    execute (rootProgram backend) (assignments.length+1) s=
      some (prepared backend b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call backend b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem prepared_memory (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) : (prepared backend b next assignments s).memory=s.memory :=
  run_memory assignments {s with pc := 0}

theorem prepared_registers (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) : (prepared backend b next assignments s).registers=s.registers :=
  run_reals assignments {s with pc := 0}

theorem prepared_pc (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) : (prepared backend b next assignments s).pc=address backend next := rfl

theorem prepared_index_frame (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) (i : ℕ) (h : ∀ a∈assignments, i≠destination a) :
    (prepared backend b next assignments s).indices i=s.indices i :=
  run_index_outside assignments {s with pc := 0} i h

theorem cache_values (backend : UniformBackend) (s : MachineState) :
    let t := prepared backend 0 1 cacheAssignments s
    t.indices 7=0 ∧ t.indices 9000=s.indices 0 ∧ t.indices 9001=s.indices 1 ∧
    t.indices 9002=s.indices 15 ∧ t.indices 9003=s.indices 16 ∧
    t.indices 9004=s.indices 17 ∧ t.indices 9005=s.indices 18 := by
  simp [prepared,callResult,relocateState,cacheAssignments,run,applyAssignment,destination,value]

theorem layout_values (backend : UniformBackend) (k arena : ℕ) (s : MachineState)
    (hK : s.indices 9000=k) (hArena : s.indices 9005=arena) (hZero : s.indices 7=0) :
    let t := prepared backend 1 2 (layoutAssignments backend) s
    t.indices 9010=2 ∧ t.indices 9011=k*k ∧ t.indices 9012=tileWords k ∧
    t.indices 9013=leftPointer k arena ∧ t.indices 9014=rightPointer k arena ∧
    t.indices 9015=productPointer k arena ∧ t.indices 9016=0 ∧ t.indices 9017=1 ∧
    t.indices 9018=0 ∧ t.indices 9020=workspaceEnd backend k arena ∧
    t.indices 0=tileWords k ∧ t.indices 16=arena := by
  simp [prepared,callResult,relocateState,layoutAssignments,run,applyAssignment,destination,value,
    hK,hArena,hZero,tileWords,leftPointer,rightPointer,productPointer,workspaceEnd]

theorem left_gather_values (backend : UniformBackend) (k e a left offset : ℕ) (s : MachineState)
    (hK : s.indices 9000=k) (hE : s.indices 9001=e) (hA : s.indices 9002=a)
    (hLeft : s.indices 9013=left) (hOffset : s.indices 9016=offset) :
    let t := prepared backend 4 5 leftGatherAssignments s
    t.indices 0=k ∧ t.indices 15=a ∧ t.indices 16=left ∧
    t.indices 20=k ∧ t.indices 21=e ∧ t.indices 22=0 ∧ t.indices 23=offset ∧
    NLAPaddedRectangularGather.GatherLayout k t := by
  simp only [prepared,callResult,relocateState]
  simp [leftGatherAssignments,run,applyAssignment,destination,value,hK,hE,hA,hLeft,hOffset]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem right_gather_values (backend : UniformBackend) (k e b right offset : ℕ) (s : MachineState)
    (hK : s.indices 9000=k) (hE : s.indices 9001=e) (hB : s.indices 9003=b)
    (hRight : s.indices 9014=right) (hOffset : s.indices 9016=offset) :
    let t := prepared backend 6 7 rightGatherAssignments s
    t.indices 0=k ∧ t.indices 15=b ∧ t.indices 16=right ∧
    t.indices 20=e ∧ t.indices 21=k ∧ t.indices 22=offset ∧ t.indices 23=0 ∧
    NLAPaddedRectangularGather.GatherLayout k t := by
  simp only [prepared,callResult,relocateState]
  simp [rightGatherAssignments,run,applyAssignment,destination,value,hK,hE,hB,hRight,hOffset]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem product_values (backend : UniformBackend) (k left right output : ℕ) (s : MachineState)
    (hK : s.indices 9000=k) (hLeft : s.indices 9013=left)
    (hRight : s.indices 9014=right) (hOutput : s.indices 9015=output) :
    let t := prepared backend 8 9 productAssignments s
    t.indices 1004=k ∧ t.indices 1005=left ∧ t.indices 1006=right ∧ t.indices 1007=output := by
  simp [prepared,callResult,relocateState,productAssignments,run,applyAssignment,destination,value,
    hK,hLeft,hRight,hOutput]

theorem accumulate_values (backend : UniformBackend) (count source arena : ℕ) (s : MachineState)
    (hCount : s.indices 9011=count) (hSource : s.indices 9015=source) (hArena : s.indices 9005=arena) :
    let t := prepared backend 10 11 accumulateAssignments s
    t.indices 0=count ∧ t.indices 16=source ∧ t.indices 17=arena := by
  simp [prepared,callResult,relocateState,accumulateAssignments,run,applyAssignment,destination,value,
    hCount,hSource,hArena]

theorem advance_values (backend : UniformBackend) (s : MachineState) :
    let t := prepared backend 13 3 advanceAssignments s
    t.indices 9016=s.indices 9016+s.indices 9000 ∧
    t.indices 9018=s.indices 9018+s.indices 9017 := by
  simp [prepared,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value]

theorem copy_values (backend : UniformBackend) (count arena output : ℕ) (s : MachineState)
    (hCount : s.indices 9011=count) (hArena : s.indices 9005=arena) (hOutput : s.indices 9004=output) :
    let t := prepared backend 14 15 copyAssignments s
    t.indices 0=count ∧ t.indices 16=arena ∧ t.indices 17=output ∧ t.indices 20=1 := by
  simp [prepared,callResult,relocateState,copyAssignments,run,applyAssignment,destination,value,
    hCount,hArena,hOutput]

theorem return_values (backend : UniformBackend) (k e output : ℕ) (s : MachineState)
    (hK : s.indices 9000=k) (hE : s.indices 9001=e) (hOutput : s.indices 9004=output) :
    let t := prepared backend 16 17 returnAssignments s
    t.indices 0=k ∧ t.indices 1=e ∧ t.indices 16=output := by
  simp [prepared,callResult,relocateState,returnAssignments,run,applyAssignment,destination,value,
    hK,hE,hOutput]

end NLABrentKungBlockSetup

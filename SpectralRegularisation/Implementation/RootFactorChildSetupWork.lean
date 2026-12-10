module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Charged static argument preparation for the factor children.
The first child uses phase2 and the outer child phase3. Both start at the
same saved child arena; the parent output is reserved before the workspace.
After the first child is rescaled into that parent output, the old source
arena is saved as the restart arena. All stores into the16-word frame are
separate actual kernels, not hidden in these natural-register assignments. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorChildSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode

def innerCallAssignments : List Assignment := [
  .literal 33514 0,.add 0 32009 33514,.add 15 33511 33514,.add 17 33513 33514,
  .add 4500 33309 33514,.literal 33529 18,.add 5 33510 33529,.literal 33000 2]

def outerCallAssignments : List Assignment := [
  .literal 33514 0,.sub 0 33300 32009,.add 15 33512 33514,.add 17 33513 33514,
  .add 4500 33309 33514,.literal 33529 18,.add 5 33510 33529,.literal 33000 3]

def firstCopyAssignments : List Assignment := [
  .literal 33514 0,.literal 33529 2,.mul 33529 33300 33529,
  .sub 16 33303 33529,.add 0 32009 33514,.add 15 33201 33514]

def saveFirstAssignments : List Assignment := [
  .literal 33514 0,.add 33202 33201 33514,.add 33201 16 33514,.add 33513 33202 33514]

def innerCallProgram : Program := program innerCallAssignments
def outerCallProgram : Program := program outerCallAssignments
def firstCopyProgram : Program := program firstCopyAssignments
def saveFirstProgram : Program := program saveFirstAssignments

theorem program_lengths :
    innerCallProgram.length=9 ∧ outerCallProgram.length=9 ∧
      firstCopyProgram.length=7 ∧ saveFirstProgram.length=5 := by
  simp [innerCallProgram,outerCallProgram,firstCopyProgram,saveFirstProgram,
    program_length,innerCallAssignments,outerCallAssignments,firstCopyAssignments,saveFirstAssignments]

theorem inner_values (k inner childArena B frame : ℕ) (s : MachineState)
    (hK : s.indices 32009=k) (hInner : s.indices 33511=inner)
    (hArena : s.indices 33513=childArena) (hB : s.indices 33309=B)
    (hFrame : s.indices 33510=frame) :
    let t:=run innerCallAssignments s
    t.indices 0=k ∧ t.indices 15=inner ∧ t.indices 17=childArena ∧
      t.indices 4500=B ∧ t.indices 5=frame+18 ∧ t.indices 33000=2 := by
  simp [innerCallAssignments,run,applyAssignment,value,destination,hK,hInner,hArena,hB,hFrame]

theorem outer_values (m k outer childArena B frame : ℕ) (s : MachineState)
    (hM : s.indices 33300=m) (hK : s.indices 32009=k)
    (hOuter : s.indices 33512=outer) (hArena : s.indices 33513=childArena)
    (hB : s.indices 33309=B) (hFrame : s.indices 33510=frame) :
    let t:=run outerCallAssignments s
    t.indices 0=m-k ∧ t.indices 15=outer ∧ t.indices 17=childArena ∧
      t.indices 4500=B ∧ t.indices 5=frame+18 ∧ t.indices 33000=3 := by
  simp [outerCallAssignments,run,applyAssignment,value,destination,hM,hK,hOuter,hArena,hB,hFrame]

theorem firstCopy_values (m k parentArena childArena : ℕ) (s : MachineState)
    (hM : s.indices 33300=m) (hK : s.indices 32009=k)
    (hWork : s.indices 33303=parentArena+2*m) (hRoots : s.indices 33201=childArena) :
    let t:=run firstCopyAssignments s
    t.indices 0=k ∧ t.indices 15=childArena ∧ t.indices 16=parentArena ∧
      t.indices 33201=childArena ∧ t.indices 33510=s.indices 33510 := by
  simp [firstCopyAssignments,run,applyAssignment,value,destination,hM,hK,hWork,hRoots,Nat.mul_comm]

theorem saveFirst_values (parentArena childArena : ℕ) (s : MachineState)
    (hTarget : s.indices 16=parentArena) (hRoots : s.indices 33201=childArena) :
    let t:=run saveFirstAssignments s
    t.indices 33201=parentArena ∧ t.indices 33202=childArena ∧
      t.indices 33513=childArena ∧ t.indices 33510=s.indices 33510 := by
  simp [saveFirstAssignments,run,applyAssignment,value,destination,hTarget,hRoots]

theorem memory_reals (args : List Assignment) (s : MachineState) :
    (run args s).memory=s.memory ∧ (run args s).registers=s.registers := by
  exact ⟨run_memory args s,run_reals args s⟩

theorem metadata_frame (args : List Assignment)
    (hArgs : args=innerCallAssignments ∨ args=outerCallAssignments ∨
      args=firstCopyAssignments ∨ args=saveFirstAssignments)
    (s : MachineState) (i : ℕ) (hi : 24 ≤ i)
    (hOut : i∉[4500,33000,33514,33529,33201,33202,33513]) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl|rfl|rfl <;>
    simp [innerCallAssignments,outerCallAssignments,firstCopyAssignments,saveFirstAssignments,destination]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hOut;omega

theorem high_frame (args : List Assignment)
    (hArgs : args=innerCallAssignments ∨ args=outerCallAssignments ∨
      args=firstCopyAssignments ∨ args=saveFirstAssignments)
    (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply metadata_frame args hArgs s i (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false];omega

theorem assignments_execute (args : List Assignment) (s : MachineState) (hpc : s.pc=0) :
    execute (program args) args.length s=some (run args s) ∧
      Halted (program args) (run args s) := by
  obtain ⟨hRun,hHalt,hPc⟩:=program_correct args s hpc
  exact ⟨hRun,hHalt⟩

end NLARootFactorChildSetup
end

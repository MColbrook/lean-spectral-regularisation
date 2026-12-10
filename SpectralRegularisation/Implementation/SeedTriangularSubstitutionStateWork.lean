module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionProgramWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowExecutionWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Executed local states and persistent parameters for ordinary descending
substitution. Increments and decrements use the charged natural instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASeedTriangularSubstitutionProgram NLAComplexSelectionMemory

def fixedIndices : List ℕ := [101000,101001,101002,101003,101004,101090,101091,101092]

structure Parameters (n matrix values basis scratch : ℕ) (s : MachineState) : Prop where
  count : s.indices 101000=n
  matrix : s.indices 101001=matrix
  values : s.indices 101002=values
  basis : s.indices 101003=basis
  scratch : s.indices 101004=scratch
  zero : s.indices 101090=0
  one : s.indices 101091=1
  two : s.indices 101092=2

theorem Parameters.transfer {n matrix values basis scratch : ℕ} {s t : MachineState}
    (h : Parameters n matrix values basis scratch s)
    (hf : ∀ r,r ∈ fixedIndices → t.indices r=s.indices r) :
    Parameters n matrix values basis scratch t := by
  exact ⟨(hf _ (by simp [fixedIndices])).trans h.count,
    (hf _ (by simp [fixedIndices])).trans h.matrix,
    (hf _ (by simp [fixedIndices])).trans h.values,
    (hf _ (by simp [fixedIndices])).trans h.basis,
    (hf _ (by simp [fixedIndices])).trans h.scratch,
    (hf _ (by simp [fixedIndices])).trans h.zero,
    (hf _ (by simp [fixedIndices])).trans h.one,
    (hf _ (by simp [fixedIndices])).trans h.two⟩

theorem Parameters.pc_transfer {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) (pc : ℕ) :
    Parameters n matrix values basis scratch {s with pc:=pc} :=
  ⟨h.count,h.matrix,h.values,h.basis,h.scratch,h.zero,h.one,h.two⟩

theorem Parameters.call_transfer {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) (b next : ℕ) :
    Parameters n matrix values basis scratch (callResult b next s) :=
  ⟨h.count,h.matrix,h.values,h.basis,h.scratch,h.zero,h.one,h.two⟩

theorem setup_parameters (s : MachineState) :
    Parameters (s.indices 101000) (s.indices 101001) (s.indices 101002)
      (s.indices 101003) (s.indices 101004) (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value]

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 0=2*(s.indices 101000*s.indices 101000) ∧
    (run setupAssignments s).indices 16=s.indices 101003 ∧
    (run setupAssignments s).indices 101100=0 := by
  simp [setupAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value]

theorem column_parameters {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    Parameters n matrix values basis scratch (run columnAssignments s) := by
  apply h.transfer
  intro r hr
  apply run_index_outside
  intro a ha
  simp only [columnAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hr <;>
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem column_values {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    (run columnAssignments s).indices 101101=s.indices 101100 ∧
    (run columnAssignments s).indices 101011=basis+2*(s.indices 101100*n+s.indices 101100) ∧
    (run columnAssignments s).indices 101012=basis+2*(s.indices 101100*n+s.indices 101100)+1 ∧
    (run columnAssignments s).indices 101100=s.indices 101100 := by
  simp [columnAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
    h.zero,h.one,h.two,h.basis,h.count]

theorem decrement_parameters {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    Parameters n matrix values basis scratch (run decrementAssignments s) := by
  apply h.transfer
  intro r hr
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [decrementAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value]

theorem decrement_values {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    (run decrementAssignments s).indices 101101=s.indices 101101-1 ∧
    (run decrementAssignments s).indices 101100=s.indices 101100 := by
  simp [decrementAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,h.one]

theorem advance_parameters {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    Parameters n matrix values basis scratch (run advanceAssignments s) := by
  apply h.transfer
  intro r hr
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [advanceAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value]

theorem advance_values {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    (run advanceAssignments s).indices 101100=s.indices 101100+1 := by
  simp [advanceAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,h.one]

def diagonalState (s : MachineState) : MachineState :=
  {s with
    pc:=4
    registers:=Function.update (Function.update s.registers 8 1) 9 0
    memory:=Function.update (Function.update s.memory (s.indices 101011) 1) (s.indices 101012) 0}

theorem diagonal_execution (s : MachineState) (hp : s.pc=0) :
    execute diagonalProgram 4 s=some (diagonalState s) ∧ Halted diagonalProgram (diagonalState s) := by
  simp [execute,step,diagonalProgram,diagonalState,hp,Halted]

theorem diagonal_memory (s : MachineState) (basis t : ℕ)
    (h0 : s.indices 101011=basis+2*t) (h1 : s.indices 101012=basis+2*t+1) :
    (diagonalState s).memory=putWord s.memory basis t 1 := by
  simp [diagonalState,putWord,h0,h1]

theorem diagonal_parameters {n matrix values basis scratch : ℕ} {s : MachineState}
    (h : Parameters n matrix values basis scratch s) :
    Parameters n matrix values basis scratch (diagonalState s) :=
  ⟨h.count,h.matrix,h.values,h.basis,h.scratch,h.zero,h.one,h.two⟩

theorem row_parameters {n matrix values basis scratch : ℕ} {s t : MachineState}
    (h : Parameters n matrix values basis scratch s)
    (hr : NLASeedTriangularSubstitutionRow.Result s t) :
    Parameters n matrix values basis scratch t := by
  apply h.transfer
  intro r hrFixed
  apply hr.indices
  simp only [fixedIndices,List.mem_cons,List.not_mem_nil,or_false] at hrFixed
  rcases hrFixed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp [NLASeedTriangularSubstitutionRowSetup.StableIndex] <;> decide

theorem guard_execution (b left right yes no : ℕ) (hb : b < 10)
    (hBlock : block b=[.indexBranchLT left right yes no]) (s : MachineState)
    (hp : s.pc=address b) :
    execute substitutionProgram 1 s=
      some {s with pc:=if s.indices left < s.indices right then yes else no} := by
  have hAt : substitutionProgram[address b]?=some (.indexBranchLT left right yes no) := by
    rw [program_split b hb,←beforeBlocks_length b hb]
    simp [hBlock]
  simp [execute,step,hp,hAt]

end NLASeedTriangularSubstitutionState
end

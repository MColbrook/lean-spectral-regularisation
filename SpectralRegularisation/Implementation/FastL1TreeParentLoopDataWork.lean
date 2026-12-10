module

public import SpectralRegularisation.Implementation.FastL1TreeParentLoopProgramWork
public import SpectralRegularisation.Implementation.FastL1TreeNodesWork

@[expose] public section

/-! Descending construction invariant: all larger heap indices already
hold their derived boundary. The initial leaf portion is supplied by the
actual preceding zero/fill programs in the complete constructor. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentLoopData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record
  NLAFastL1TreeBoundaryData NLAFastL1TreeNodes NLAFastL1TreeParentLoopProgram

def Boundaries (P : ℕ) (xs : List Record) (treeBase start : ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ i,start ≤ i → i<2*P-1 → Boundary memory (treeBase+9*i) (nodeRecord P xs i)

structure Data (P : ℕ) (xs : List Record) (treeBase current : ℕ) (s : MachineState) : Prop where
  power : s.indices 114481=P
  tree_base : s.indices 114483=treeBase
  counter : s.indices 114490=current
  zero : s.indices 114484=0
  one : s.indices 114485=1
  nine : s.indices 114487=9
  two : s.indices 114494=2
  bound : current ≤ P-1
  boundaries : Boundaries P xs treeBase current s.memory

theorem data_pc {P : ℕ} {xs : List Record} {treeBase j : ℕ} {s : MachineState}
    (h : Data P xs treeBase j s) (pc : ℕ) : Data P xs treeBase j {s with pc:=pc}:=by exact {h with}

theorem setup_data (P treeBase : ℕ) (xs : List Record) (s : MachineState)
    (hP : s.indices 114481=P) (hB : s.indices 114483=treeBase)
    (hLeaves : Boundaries P xs treeBase (P-1) s.memory) :
    Data P xs treeBase (P-1) (run setupAssignments s) := by
  refine {power:=?_,tree_base:=?_,counter:=?_,zero:=?_,one:=?_,nine:=?_,two:=?_,bound:=le_rfl,boundaries:=?_}
  all_goals first
    | (rw [run_memory];exact hLeaves)
    | simp [setupAssignments,run,applyAssignment,destination,value,hP,hB]

theorem prepare_values (P treeBase k : ℕ) (xs : List Record) (s : MachineState)
    (h : Data P xs treeBase (k+1) s) :
    (run prepareAssignments s).indices 114490=k ∧
    (run prepareAssignments s).indices 114470=treeBase+9*(2*k+1) ∧
    (run prepareAssignments s).indices 114471=treeBase+9*(2*k+2) ∧
    (run prepareAssignments s).indices 114472=treeBase+9*k ∧
    (run prepareAssignments s).indices 114481=P ∧
    (run prepareAssignments s).indices 114483=treeBase ∧
    (run prepareAssignments s).indices 114484=0 ∧
    (run prepareAssignments s).indices 114485=1 ∧
    (run prepareAssignments s).indices 114487=9 ∧
    (run prepareAssignments s).indices 114494=2 := by
  simp [prepareAssignments,run,applyAssignment,destination,value,h.counter,h.tree_base,
    h.one,h.two,h.nine,h.power,h.zero,Nat.mul_comm,Nat.add_assoc]

end NLAFastL1TreeParentLoopData
end

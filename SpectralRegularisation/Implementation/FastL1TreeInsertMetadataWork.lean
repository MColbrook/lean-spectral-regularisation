module

public import SpectralRegularisation.Implementation.FastL1TreeInsertRankWork

@[expose] public section

/-! Stored descent metadata and immutable source facts. Scene is derived
from the actual generated/sorted records; it is proof history, not an
additional table or ordering certificate accepted by the raw endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertMetadata
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeNodes
  NLAFastL1KeyLabelOrder NLAFastL1TreeParentLoopData NLAFastL1TreeInsertProgram
  NLAFastL1TreeInsertCompare NLAFastL1TreeInsertGuide

structure Scene (xs : List Record) (labels : ℕ → ℕ) : Prop where
  order : xs.Pairwise Earlier
  label_word : ∀ g,g<xs.length → label (xs.getD g defaultRecord)=(labels g:ℝ)
  injective : ∀ i<xs.length,∀ j<xs.length,labels i=labels j → i=j

structure Metadata (D treeBase : ℕ) (xs : List Record) (labels : ℕ → ℕ) (f : ℕ → ℝ)
    (g d row : ℕ) (s : MachineState) : Prop where
  base : s.indices 114500=treeBase
  limit : s.indices 114501=2^D-1
  index : s.indices 114502=nodeIndex d row
  zero : s.indices 114510=0
  one : s.indices 114511=1
  two : s.indices 114512=2
  nine : s.indices 114513=9
  point_value : s.registers 6=f (labels g)
  point_label : s.registers 7=(labels g:ℝ)
  point_key : s.registers 14=key (xs.getD g defaultRecord)
  boundaries : Boundaries (2^D) xs treeBase 0 s.memory

theorem metadata_pc {D treeBase : ℕ} {xs : List Record} {labels : ℕ → ℕ} {f : ℕ → ℝ}
    {g d row : ℕ} {s : MachineState} (h : Metadata D treeBase xs labels f g d row s) (pc : ℕ) :
    Metadata D treeBase xs labels f g d row {s with pc:=pc}:=by exact {h with}

theorem node_metadata {D treeBase : ℕ} {xs : List Record} {labels : ℕ → ℕ} {f : ℕ → ℝ}
    {g d row : ℕ} {s : MachineState} (h : Metadata D treeBase xs labels f g d row s) :
    Metadata D treeBase xs labels f g d row (nodeState s) := by
  exact {
    base:=by simpa [nodeState] using h.base
    limit:=by simpa [nodeState] using h.limit
    index:=by simpa [nodeState] using h.index
    zero:=by simpa [nodeState] using h.zero
    one:=by simpa [nodeState] using h.one
    two:=by simpa [nodeState] using h.two
    nine:=by simpa [nodeState] using h.nine
    point_value:=h.point_value
    point_label:=h.point_label
    point_key:=h.point_key
    boundaries:=h.boundaries}

theorem node_address {D treeBase : ℕ} {xs : List Record} {labels : ℕ → ℕ} {f : ℕ → ℝ}
    {g d row : ℕ} {s : MachineState} (h : Metadata D treeBase xs labels f g d row s) :
    (nodeState s).indices 114410=treeBase+9*nodeIndex d row := by simp [nodeState,h.base,h.index]

theorem guide_parameters (s : MachineState) :
    (guideOutput s).indices 114500=s.indices 114500 ∧
    (guideOutput s).indices 114501=s.indices 114501 ∧
    (guideOutput s).indices 114510=s.indices 114510 ∧
    (guideOutput s).indices 114511=s.indices 114511 ∧
    (guideOutput s).indices 114512=s.indices 114512 ∧
    (guideOutput s).indices 114513=s.indices 114513 := by
  dsimp only [guideOutput]
  split_ifs <;> simp [leftState,rightState,boundaryReady,guideReady]

theorem guide_points (s : MachineState) :
    (guideOutput s).registers 6=s.registers 6 ∧
    (guideOutput s).registers 7=s.registers 7 ∧
    (guideOutput s).registers 14=s.registers 14 := by
  dsimp only [guideOutput]
  split_ifs <;> simp [leftState,rightState,boundaryReady,guideReady]

end NLAFastL1TreeInsertMetadata
end

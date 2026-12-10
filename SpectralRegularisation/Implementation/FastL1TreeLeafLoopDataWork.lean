module

public import SpectralRegularisation.Implementation.FastL1TreeLeafLoopProgramWork
public import SpectralRegularisation.Implementation.FastL1TreeLeafMemoryWork
public import SpectralRegularisation.Implementation.FastL1RecordMergePassGeometryWork

@[expose] public section

/-! Remaining ordinary input-record span for valid-leaf initialization.
The loop count and all strides are actual stored Nat words. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafLoopData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record
  NLAFastL1RecordMemory NLAFastL1TreeLeafLoopProgram

structure Data (xs : List Record) (sourceBase destinationBase current : ℕ) (s : MachineState) : Prop where
  count : s.indices 114480=current+xs.length
  counter : s.indices 114488=current
  source : s.indices 114470=sourceBase
  destination : s.indices 114471=destinationBase
  one : s.indices 114485=1
  three : s.indices 114486=3
  nine : s.indices 114487=9
  read_source : ReadsRows s.memory sourceBase xs

theorem data_pc {xs : List Record} {source destination j : ℕ} {s : MachineState}
    (h : Data xs source destination j s) (pc : ℕ) :
    Data xs source destination j {s with pc:=pc}:=by exact {h with}

theorem setup_data (xs : List Record) (source treeBase P : ℕ) (s : MachineState)
    (hN : s.indices 114480=xs.length) (hP : s.indices 114481=P)
    (hS : s.indices 114482=source) (hB : s.indices 114483=treeBase)
    (hRead : ReadsRows s.memory source xs) :
    Data xs source (treeBase+9*(P-1)) 0 (run setupAssignments s) := by
  refine {count:=?_,counter:=?_,source:=?_,destination:=?_,one:=?_,three:=?_,nine:=?_,read_source:=?_}
  all_goals first
    | (rw [run_memory];exact hRead)
    | simp [setupAssignments,run,applyAssignment,destination,value,hN,hP,hS,hB,Nat.mul_comm]

end NLAFastL1TreeLeafLoopData
end

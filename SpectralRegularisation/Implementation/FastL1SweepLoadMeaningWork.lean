module

public import SpectralRegularisation.Implementation.FastL1SweepLoadWork
public import SpectralRegularisation.Implementation.FastL1RecordReadAtWork

@[expose] public section

/-! Loaded REAL fields are exactly the typed sorted-record fields at
the current ordinary Nat counter. The lookup follows ReadsRows, not a
separate supplied table, decoder or rank-oracle premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepLoadMeaning
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordReadAt NLAFastL1SweepLoad

theorem read_fields (s : MachineState) (base i : ℕ) (xs : List Record) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows s.memory base xs) :
    s.memory (base+3*i)=key (xs.getD i fallback) ∧
    s.memory (base+3*i+1)=label (xs.getD i fallback) ∧
    s.memory (base+3*i+2)=payload (xs.getD i fallback) := by
  have hRow:=readsRows_getD s.memory base xs i fallback hi hRead
  exact ⟨congrArg key hRow,congrArg label hRow,congrArg payload hRow⟩

theorem query_ready_values (s : MachineState) (base i : ℕ) (xs : List Record) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows s.memory base xs) (hPtr : s.indices 114705=base+3*i) :
    (queryReady s).registers 18=key (xs.getD i fallback) ∧
    (queryReady s).registers 19=payload (xs.getD i fallback)-key (xs.getD i fallback) := by
  obtain ⟨hKey,hLabel,hPayload⟩:=read_fields s base i xs fallback hi hRead
  simp [queryReady,hPtr,hKey,hPayload]

theorem next_ready_value (s : MachineState) (base i : ℕ) (xs : List Record) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows s.memory base xs) (hPtr : s.indices 114706=base+3*i) :
    (nextReady s).registers 0=key (xs.getD i fallback) := by
  have hKey:=(read_fields s base i xs fallback hi hRead).1
  simp [nextReady,hPtr,hKey]

theorem insert_ready_values (s : MachineState) (base i : ℕ) (xs : List Record) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows s.memory base xs) (hPtr : s.indices 114706=base+3*i)
    (hKey : s.registers 0=key (xs.getD i fallback)) :
    (insertReady s).registers 7=label (xs.getD i fallback) ∧
    (insertReady s).registers 6=payload (xs.getD i fallback)-key (xs.getD i fallback) ∧
    (insertReady s).registers 14=s.registers 23-payload (xs.getD i fallback) ∧
    (insertReady s).registers 18=s.registers 18 ∧ (insertReady s).registers 19=s.registers 19 := by
  obtain ⟨hWordKey,hLabel,hPayload⟩:=read_fields s base i xs fallback hi hRead
  simp [insertReady,hPtr,hLabel,hPayload,hKey]

theorem query_point_values (s : MachineState) (base i : ℕ) (xs : List Record) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows s.memory base xs) (hPtr : s.indices 114705=base+3*i) :
    (queryPoint s).registers 7=label (xs.getD i fallback) ∧
    (queryPoint s).registers 14=s.registers 23-payload (xs.getD i fallback) ∧
    (queryPoint s).registers 19=s.registers 19 := by
  obtain ⟨hKey,hLabel,hPayload⟩:=read_fields s base i xs fallback hi hRead
  simp [queryPoint,hPtr,hLabel,hPayload]

end NLAFastL1SweepLoadMeaning
end

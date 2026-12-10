module

public import SpectralRegularisation.Implementation.FastL1RecordMergeMachineWork
public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork

@[expose] public section

/-! Exact three-word emission and frames for the freshly checked record
merge. The whole output/source disjointness is derived by its caller. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeFrames
open DeterministicSpectralRegularisation NLAFastL1RecordMergeMachine
  NLAFastL1Record NLAFastL1RecordMemory

theorem setup_constants (s : MachineState) : (setupState s).indices 114337=1 ∧
    (setupState s).indices 114338=0 ∧ (setupState s).indices 114339=3 := by simp [setupState]

theorem setup_pointers (s : MachineState) : (setupState s).indices 114330=s.indices 114322 ∧
    (setupState s).indices 114331=s.indices 114323 ∧
    (setupState s).indices 114332=s.indices 114324 := by simp [setupState]

theorem setup_limits (s : MachineState) :
    (setupState s).indices 114333=s.indices 114322+3*s.indices 114320 ∧
    (setupState s).indices 114334=s.indices 114323+3*s.indices 114321 ∧
    (setupState s).indices 114335=s.indices 114320+s.indices 114321 ∧
    (setupState s).indices 114336=0 := by simp [setupState]

theorem setup_index_frame (s : MachineState) (i : ℕ) (hi : i<114330 ∨ 114343 ≤ i) :
    (setupState s).indices i=s.indices i := by
  simp only [setupState,Function.update_apply]
  split_ifs <;> (first | rfl | omega)

theorem emitted_indices (s : MachineState) :
    (emitted s).indices 114342=s.indices 114342+2 ∧
    (emitted s).indices 114332=s.indices 114332+3 ∧
    (emitted s).indices 114336=s.indices 114336+1 := by
  simp [emitted,copyAdvance,copyFinish,Nat.add_assoc]

theorem emitted_index_frame (s : MachineState) (i : ℕ)
    (h1 : i≠114342) (h2 : i≠114332) (h3 : i≠114336) :
    (emitted s).indices i=s.indices i := by simp [emitted,copyAdvance,copyFinish,h1,h2,h3]

theorem emitted_real_frame (s : MachineState) (i : ℕ) (hi : i≠0) :
    (emitted s).registers i=s.registers i := by simp [emitted,copyAdvance,copyFinish,hi]

theorem emitted_memory (s : MachineState)
    (hSep : s.indices 114332+3 ≤ s.indices 114342 ∨ s.indices 114342+3 ≤ s.indices 114332) :
    (emitted s).memory=NLARealMergeMemory.writeList s.memory (s.indices 114332)
      [s.memory (s.indices 114342),s.memory (s.indices 114342+1),s.memory (s.indices 114342+2)] := by
  have h10 : s.indices 114342+1≠s.indices 114332:=by omega
  have h20 : s.indices 114342+2≠s.indices 114332:=by omega
  have h21 : s.indices 114342+2≠s.indices 114332+1:=by omega
  simp [emitted,copyAdvance,copyFinish,NLARealMergeMemory.writeList,Nat.add_assoc,h10,h20,h21]

theorem emitted_record (s : MachineState) (r : Record)
    (hRead : readRecord s.memory (s.indices 114342) 0=r)
    (hSep : s.indices 114332+3 ≤ s.indices 114342 ∨ s.indices 114342+3 ≤ s.indices 114332) :
    (emitted s).memory=writeRows s.memory (s.indices 114332) [r] := by
  have hx:=congrArg key hRead
  have hl:=congrArg label hRead
  have hy:=congrArg payload hRead
  simp only [read_key,read_label,read_payload,Nat.mul_zero,Nat.add_zero] at hx hl hy
  rw [emitted_memory s hSep,hx,hl,hy]
  rfl

end NLAFastL1RecordMergeFrames
end

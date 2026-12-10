module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Returned (initial f : MachineState) : Prop where
  low : ∀ i, i=0 ∨ (15 ≤ i ∧ i ≤ 31) → f.indices i=initial.indices i
  descending : f.indices 32=descendingBase initial
  row : f.indices 33=rowBase initial
  updated : f.indices 34=updatedBase initial
  frontier : f.indices 35=workspaceEnd initial

theorem restored_values {initial s : MachineState} (h : Allocated initial s) :
    Returned initial (run restoreAssignments s) := by
  have hLow : ∀ i, i=0 ∨ (15 ≤ i ∧ i ≤ 31) →
      (run restoreAssignments s).indices i=s.indices (cacheSlot i) := by
    intro i hi
    rcases hi with rfl|⟨hlo,hhi⟩
    · simp [restoreAssignments,run,applyAssignment,destination,value,cacheSlot,h.zero]
    · interval_cases i <;>
        simp [restoreAssignments,run,applyAssignment,destination,value,cacheSlot,h.zero]
  constructor
  · intro i hi
    exact (hLow i hi).trans (h.low i hi)
  · simp [restoreAssignments,run,applyAssignment,destination,value,h.descending,h.zero]
  · simp [restoreAssignments,run,applyAssignment,destination,value,h.row,h.zero]
  · simp [restoreAssignments,run,applyAssignment,destination,value,h.updated,h.zero]
  · simp [restoreAssignments,run,applyAssignment,destination,value,h.frontier,h.zero]

theorem Returned.indices_transfer {initial s f : MachineState}
    (h : Returned initial s) (hi : f.indices=s.indices) : Returned initial f :=
  ⟨fun i hik => (congrFun hi i).trans (h.low i hik),
    (congrFun hi 32).trans h.descending,(congrFun hi 33).trans h.row,
    (congrFun hi 34).trans h.updated,(congrFun hi 35).trans h.frontier⟩

theorem FinalData.transfer {initial s f : MachineState} (h : FinalData initial s)
    (ha : Allocated initial f) (hm : f.memory=s.memory) (hf : ForeignFrame s f) :
    FinalData initial f := by
  constructor
  · exact ⟨ha,fun addr had => (congrFun hm addr).trans (h.outside addr had),h.foreign.trans hf⟩
  · simpa only [hm] using h.row
  · simpa only [hm] using h.updated

structure Output (initial f : MachineState) extends Returned initial f : Prop where
  data : FinalData initial f

theorem Output.fields_transfer {initial s f : MachineState} (h : Output initial s)
    (hm : f.memory=s.memory) (hr : f.registers=s.registers) (hi : f.indices=s.indices) :
    Output initial f := by
  refine ⟨h.toReturned.indices_transfer hi,?_⟩
  exact h.data.transfer (h.data.allocated.preserved (fun i _ _ => congrFun hi i))
    hm ⟨fun i _ => congrFun hi i,fun r _ => congrFun hr r⟩

end NLARootSeedRowUpdateMachine
end

module

public import SpectralRegularisation.Implementation.RootSeedTargetRowRetainedWork

@[expose] public section

/-! Publish the row-update workspace frontier by two executed natural
assignments. The earlier target/source data and precision remain intact. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedRowUpdateMachine
  NLARootSeedTargetRowProgram NLARootSeedTargetRowRetained

theorem row_advance_frame {initial rowFinal : MachineState} (h : Output initial rowFinal)
    (ticks : ℕ) (he : execute rowUpdateProgram ticks initial=some rowFinal) :
    Frame initial (run advanceAssignments {rowFinal with pc:=0}) := by
  let final := run advanceAssignments {rowFinal with pc:=0}
  have hPrecision : rowFinal.indices 4500=initial.indices 4500 :=
    execute_keeps_index rowUpdateProgram 4500 ticks initial rowFinal row_keeps_precision he
  constructor
  · intro i hi
    change final.indices i=initial.indices i
    rw [advance_frame {rowFinal with pc:=0} i (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega)]
    rcases hi with hi | hi | hi | hi
    · exact h.low i (Or.inl hi)
    · subst i;exact hPrecision
    · exact h.low i (Or.inr ⟨hi.1,by omega⟩)
    · exact h.data.foreign.indices i hi.1
  · intro i hi
    exact (congrFun (run_reals advanceAssignments {rowFinal with pc:=0}) i).trans (h.data.foreign.reals i hi)
  · intro x hx
    exact (congrFun (run_memory advanceAssignments {rowFinal with pc:=0}) x).trans (h.data.outside x (Or.inl hx))
  · have hh : final.indices 31=workspaceEnd initial := (advance_values {rowFinal with pc:=0}).1.trans h.frontier
    rw [hh]
    unfold workspaceEnd updatedBase rowBase transposeBase descendingBase differenceBase
    omega

theorem advance_updated (s : MachineState) :
    (run advanceAssignments {s with pc:=0}).indices 34=s.indices 34 ∧
      (run advanceAssignments {s with pc:=0}).memory=s.memory :=
  ⟨advance_frame {s with pc:=0} 34 (by decide) (by decide),run_memory advanceAssignments {s with pc:=0}⟩

theorem advance_h_span {initial rowFinal : MachineState} (h : Output initial rowFinal) :
    (run advanceAssignments {rowFinal with pc:=0}).indices 34+
      2*((run advanceAssignments {rowFinal with pc:=0}).indices 0*
        (run advanceAssignments {rowFinal with pc:=0}).indices 0)=
      (run advanceAssignments {rowFinal with pc:=0}).indices 31 := by
  rw [advance_frame {rowFinal with pc:=0} 34 (by decide) (by decide),
    advance_frame {rowFinal with pc:=0} 0 (by decide) (by decide),
    (advance_values {rowFinal with pc:=0}).1,h.updated,h.frontier,h.low 0 (Or.inl rfl)]
  rfl

theorem frame_pc_transfer {initial final : MachineState} (h : Frame initial final)
    (inputPC outputPC : ℕ) : Frame {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.indices,h.reals,h.memory_prefix,h.frontier⟩

end NLARootSeedTargetRowAdvance
end

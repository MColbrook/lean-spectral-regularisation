module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixInitialWork

@[expose] public section

/-! Actual ordinary setup/reset/advance/return calls for the nested loops.
Generic caller relocation and pc-only state bridges are attributed to the
ordinary rectangular transpose setup. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache

theorem prepared_memory (b next : ℕ) (args : List Assignment) (t : MachineState) :
    (prepared b next args t).memory=t.memory := run_memory _ _
theorem prepared_registers (b next : ℕ) (args : List Assignment) (t : MachineState) :
    (prepared b next args t).registers=t.registers := run_reals _ _
theorem prepared_index (b next : ℕ) (args : List Assignment) (t : MachineState)
    (i : ℕ) (hi : ∀ a∈args,i ≠ destination a) :
    (prepared b next args t).indices i=t.indices i := run_index_outside _ _ _ hi

theorem setup_execution (b next : ℕ) (args : List Assignment) (hb : b<9)
    (hBlock : block b=call b next (program args)) (t : MachineState) (hp : t.pc=address b) :
    execute matrixProgram (args.length+1) t=some (prepared b next args t) := by
  obtain ⟨he,hh,hpc⟩:=program_correct args {t with pc:=0} rfl
  exact execute_call b next (program args) hb hBlock t _ hp args.length he hh

theorem assignment_frame (args : List Assignment)
    (hArgs : args∈[initialAssignments,resetAssignments,advanceAssignments,outerAssignments,returnAssignments])
    (t : MachineState) (i : ℕ) (hi : 42110 ≤ i) (hout : i<112000 ∨ 113000 ≤ i) :
    (run args t).indices i=t.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
  rcases hArgs with rfl|rfl|rfl|rfl|rfl <;>
    simp [initialAssignments,resetAssignments,advanceAssignments,outerAssignments,returnAssignments,destination] <;> omega

theorem initial_prepared (initial : MachineState) :
    Cache initial 0 0 0 (prepared 0 1 initialAssignments initial) := by
  have h:=NLALocalIterationCauchyMatrixInitial.initial_cache {initial with pc:=0}
  exact (h.transfer (u:=prepared 0 1 initialAssignments initial) (fun _ _=>rfl)).initial_reset_pc

theorem Cache.reset {initial t : MachineState} {α β e : ℕ} (h : Cache initial α β e t) :
    Cache initial α 0 e (prepared 2 3 resetAssignments t) := by
  constructor <;>
    simp [prepared,callResult,run,resetAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      h.count,h.rightRank,h.leftRank,h.queries,h.poles,h.right,h.left,h.query,h.arena,h.value,h.derivative,h.leftRow,h.valueBase,h.derivativeBase,h.scratchBase,h.entries,h.outputStride,h.rowStride,h.completed,h.zero,h.one,h.two]

theorem Cache.outer {initial t : MachineState} {α β e : ℕ} (h : Cache initial α β e t) :
    Cache initial (α+1) β e (prepared 6 1 outerAssignments t) := by
  constructor <;>
    simp [prepared,callResult,run,outerAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      h.count,h.rightRank,h.leftRank,h.queries,h.poles,h.right,h.left,h.query,h.arena,h.value,h.derivative,h.leftRow,h.rightRow,h.valueBase,h.derivativeBase,h.scratchBase,h.entries,h.outputStride,h.rowStride,h.completed,h.zero,h.one,h.two]

theorem Cache.advance {initial t : MachineState} {α β e : ℕ} (h : Cache initial α β e t)
    (hEnd : t.indices 17=NLALocalIterationScalarCauchyJetProgram.finalEnd
      (order initial) (queries initial) (arenaAfter (order initial) (queries initial)
        (scratchBase (order initial) (rightRank initial) (leftRank initial) (queries initial)
          (frontier initial)) e)) :
    Cache initial α (β+1) (e+1) (prepared 5 3 advanceAssignments t) := by
  constructor <;>
    simp [prepared,callResult,run,advanceAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      h.count,h.rightRank,h.leftRank,h.queries,h.poles,h.right,h.left,h.query,h.value,h.derivative,h.leftRow,h.rightRow,h.valueBase,h.derivativeBase,h.scratchBase,h.entries,h.outputStride,h.rowStride,h.completed,h.zero,h.one,h.two,hEnd,arenaAfter,Nat.mul_add,Nat.add_assoc]

theorem return_values {initial t : MachineState} {α β e : ℕ} (h : Cache initial α β e t) :
    (prepared 7 8 returnAssignments t).indices 0=queries initial ∧
    (prepared 7 8 returnAssignments t).indices 1=leftRank initial ∧
    (prepared 7 8 returnAssignments t).indices 2=rightRank initial ∧
    (prepared 7 8 returnAssignments t).indices 15=frontier initial ∧
    (prepared 7 8 returnAssignments t).indices 16=derivativeBase (order initial) (rightRank initial)
      (leftRank initial) (queries initial) (frontier initial) ∧
    (prepared 7 8 returnAssignments t).indices 17=arenaAfter (order initial) (queries initial)
      (scratchBase (order initial) (rightRank initial) (leftRank initial) (queries initial)
        (frontier initial)) e ∧
    (prepared 7 8 returnAssignments t).indices 31=arenaAfter (order initial) (queries initial)
      (scratchBase (order initial) (rightRank initial) (leftRank initial) (queries initial)
        (frontier initial)) e := by
  simp [prepared,callResult,run,returnAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
    h.queries,h.leftRank,h.rightRank,h.valueBase,h.derivativeBase,h.arena,h.zero]

end NLALocalIterationCauchyMatrixSetup
end


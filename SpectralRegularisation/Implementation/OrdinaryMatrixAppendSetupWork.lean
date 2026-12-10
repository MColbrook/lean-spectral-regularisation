module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAOrdinaryMatrixAppendProgram NLAOrdinaryMatrixAppendInvariant
open NLAOrdinaryMatrixAppendControl

theorem setup_execute (rows count source tail output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hr : s.indices 49600=rows) (hc : s.indices 49601=count)
    (hs : s.indices 49602=source) (ht : s.indices 49603=tail)
    (ho : s.indices 49604=output) :
    ∃ready,execute matrixProgram 16 s=some ready ∧ ready.pc=address 1 ∧
      Invariant rows count source tail output s 0 ready := by
  let zero : MachineState:={s with pc:=0}
  let v:=run setupAssignments zero
  obtain ⟨ev,hv,_⟩:=program_correct setupAssignments zero rfl
  let ready:=callResult 0 1 v
  have he : execute matrixProgram 16 s=some ready := by
    simpa [setupAssignments] using execute_call 0 1 (program setupAssignments)
      (by decide) rfl s v hp setupAssignments.length ev hv
  have hvCache:=setup_cached rows count source tail output zero hr hc hs ht ho
  have hcReady : Cached rows count source tail output 0 ready :=
    cached_transfer rows count source tail output 0 v ready hvCache (fun _ _=>rfl)
  refine ⟨ready,he,rfl,hcReady,?_,?_,?_,?_,?_⟩
  · intro j hj
    omega
  · intro j hj
    omega
  · intro x hx
    exact congrFun (run_memory setupAssignments zero) x
  · intro i hi
    exact assignments_high setupAssignments (Or.inl rfl) zero i hi
  · intro i hi
    exact congrFun (run_reals setupAssignments zero) i

theorem advance_execute (rows count source tail output row : ℕ) (s : MachineState)
    (hp : s.pc=address 4) (h : Cached rows count source tail output row s) :
    ∃t,execute matrixProgram 4 s=some t ∧
      matrixProgram[t.pc]?=some (.indexAdd 49705 49705 49791 (address 1)) ∧
      t.indices 49705=row ∧ t.indices 49700=rows ∧ t.indices 49791=1 ∧
      Cached rows count source tail output (row+1) (countedLoopBump t 49705 49791 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀i,49800≤ i → t.indices i=s.indices i) := by
  let zero : MachineState:={s with pc:=0}
  have hcZero : Cached rows count source tail output row zero :=
    cached_transfer rows count source tail output row s zero h (fun _ _=>rfl)
  let v:=run advanceAssignments zero
  obtain ⟨ev,hv,_⟩:=program_correct advanceAssignments zero rfl
  let t:=callResult 4 5 v
  have he : execute matrixProgram 4 s=some t := by
    simpa [advanceAssignments] using execute_call 4 5 (program advanceAssignments)
      (by decide) rfl s v hp advanceAssignments.length ev hv
  have hCachedOld:=advance_cached rows count source tail output row zero hcZero
  have hCached : Cached rows count source tail output (row+1)
      (countedLoopBump t 49705 49791 (address 1)) :=
    cached_transfer rows count source tail output (row+1)
      (countedLoopBump v 49705 49791 (address 1)) _ hCachedOld (fun _ _=>rfl)
  refine ⟨t,he,?_,?_,?_,?_,hCached,run_memory advanceAssignments zero,
    run_reals advanceAssignments zero,?_⟩
  · exact bump_instruction
  · change (run advanceAssignments zero).indices 49705=row
    simp [advanceAssignments,run,applyAssignment,value,destination,hcZero.counter_eq]
  · change (run advanceAssignments zero).indices 49700=rows
    simp [advanceAssignments,run,applyAssignment,value,destination,hcZero.rows_eq]
  · change (run advanceAssignments zero).indices 49791=1
    simp [advanceAssignments,run,applyAssignment,value,destination,hcZero.one_eq]
  · intro i hi
    exact assignments_high advanceAssignments (Or.inr (Or.inr (Or.inl rfl))) zero i hi

end NLAOrdinaryMatrixAppendSetup

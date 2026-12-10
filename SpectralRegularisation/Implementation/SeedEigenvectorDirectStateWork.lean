module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectSaveWork

@[expose] public section

/-! Cache and metadata facts for the executed V-to-F allocator. No matrix
entries or execution history are supplied as hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirectState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedEigenvectorDirectProgram NLASeedEigenvectorDirectSave

theorem run_pc_override (assignments : List Assignment) (s : MachineState) (pc : ℕ) :
    run assignments {s with pc:=pc}={run assignments s with pc:=pc+assignments.length} := by
  induction assignments generalizing s pc with
  | nil => simp [run]
  | cons a tail ih =>
    rw [run]
    have ha : applyAssignment a {s with pc:=pc}={applyAssignment a s with pc:=pc+1} := rfl
    rw [ha,ih]
    simp [run,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

structure Cache (initial current : MachineState) : Prop where
  n : current.indices 99000=initial.indices 0
  left : current.indices 99001=initial.indices 29
  nodes : current.indices 99002=initial.indices 91051
  base : current.indices 99003=initial.indices 31
  output : current.indices 99006=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  frontier : current.indices 99007=initial.indices 31+4*(initial.indices 0*initial.indices 0)
  zero : current.indices 99990=0
  backup0 : current.indices 99500=initial.indices 0
  backup4500 : current.indices 99545=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → current.indices (99500+i)=initial.indices i

theorem Cache.transfer {initial current final : MachineState} (h : Cache initial current)
    (hf : ∀ i,99000 ≤ i → final.indices i=current.indices i) : Cache initial final := by
  refine ⟨(hf _ (by omega)).trans h.n,(hf _ (by omega)).trans h.left,
    (hf _ (by omega)).trans h.nodes,(hf _ (by omega)).trans h.base,
    (hf _ (by omega)).trans h.output,(hf _ (by omega)).trans h.frontier,
    (hf _ (by omega)).trans h.zero,(hf _ (by omega)).trans h.backup0,
    (hf _ (by omega)).trans h.backup4500,?_⟩
  intro i hi hj
  exact (hf _ (by omega)).trans (h.metadata i hi hj)

theorem Cache.pc_transfer {initial current : MachineState} (h : Cache initial current)
    (inputPC outputPC : ℕ) : Cache {initial with pc:=inputPC} {current with pc:=outputPC} :=
  ⟨h.n,h.left,h.nodes,h.base,h.output,h.frontier,h.zero,h.backup0,h.backup4500,h.metadata⟩

theorem cache_saved (initial : MachineState) : Cache initial (run saveAssignments initial) := by
  have h:=save_values initial
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,save_zero initial,?_,?_,save_metadata initial⟩
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by omega)
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by omega)

theorem matrix_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 47000 ∨ 47004 < i) :
    (run matrixAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [matrixAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega

theorem cache_matrix {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run matrixAssignments current) :=
  h.transfer (fun i hi=>matrix_index_frame current i (Or.inr (by omega)))

theorem matrix_abi {initial current : MachineState} (h : Cache initial current) :
    (run matrixAssignments current).indices 47000=initial.indices 0 ∧
    (run matrixAssignments current).indices 47001=initial.indices 0 ∧
    (run matrixAssignments current).indices 47002=initial.indices 29 ∧
    (run matrixAssignments current).indices 47003=initial.indices 31 ∧
    (run matrixAssignments current).indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0) := by
  simp [matrixAssignments,run,applyAssignment,destination,value,
    h.n,h.left,h.base,h.output,h.zero]

theorem restore_destination_bounds :
    restoreAssignments.all (fun a=>decide (destination a=0 ∨ destination a=4500 ∨
      (15 ≤ destination a ∧ destination a ≤ 35)))=true := by decide

theorem restore_index_frame (s : MachineState) (i : ℕ)
    (h0 : i ≠ 0) (h4500 : i ≠ 4500) (hi : i < 15 ∨ 35 < i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a=0 ∨ destination a=4500 ∨
      (15 ≤ destination a ∧ destination a ≤ 35) :=
    of_decide_eq_true ((List.all_eq_true.mp restore_destination_bounds) a ha)
  omega

theorem restore_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 99990 ∈ restoreAssignments) (hs : 99000 ≤ source)
    (hz : s.indices 99990=0) :
    (run restoreAssignments s).indices d=s.indices source := by
  have he:=run_equations restoreAssignments restore_safe s (.add d source 99990) hm
  change (run restoreAssignments s).indices d=
    (run restoreAssignments s).indices source+(run restoreAssignments s).indices 99990 at he
  rw [restore_index_frame s source (by omega) (by omega) (Or.inr (by omega)),
    restore_index_frame s 99990 (by omega) (by omega) (Or.inr (by omega)),hz,Nat.add_zero] at he
  exact he

theorem restore_values {initial current : MachineState} (h : Cache initial current) :
    (run restoreAssignments current).indices 0=initial.indices 0 ∧
    (run restoreAssignments current).indices 4500=initial.indices 4500 ∧
    (∀ i,15 ≤ i → i ≤ 35 → (run restoreAssignments current).indices i=initial.indices i) := by
  refine ⟨?_,?_,?_⟩
  · exact (restore_copy current 0 99500 (by simp [restoreAssignments]) (by omega) h.zero).trans h.backup0
  · exact (restore_copy current 4500 99545 (by simp [restoreAssignments]) (by omega) h.zero).trans h.backup4500
  · intro i hi hj
    have hm : Assignment.add i (99500+i) 99990 ∈ restoreAssignments := by
      interval_cases i <;> simp [restoreAssignments,List.range_succ]
    exact (restore_copy current i (99500+i) hm (by omega) h.zero).trans (h.metadata i hi hj)

theorem cache_restore {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run restoreAssignments current) :=
  h.transfer (fun i hi=>restore_index_frame current i (by omega) (by omega) (Or.inr (by omega)))

theorem publish_index_frame (s : MachineState) (i : ℕ)
    (h31 : i ≠ 31) (hF : i ≠ 91060) (hfront : i ≠ 91070) :
    (run publishAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [publishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [destination] <;> omega

theorem publish_values {initial current : MachineState} (h : Cache initial current) :
    (run publishAssignments current).indices 31=initial.indices 31+4*(initial.indices 0*initial.indices 0) ∧
    (run publishAssignments current).indices 91060=initial.indices 31+2*(initial.indices 0*initial.indices 0) ∧
    (run publishAssignments current).indices 91070=initial.indices 31+4*(initial.indices 0*initial.indices 0) := by
  simp [publishAssignments,run,applyAssignment,destination,value,h.frontier,h.output,h.zero]

end NLASeedEigenvectorDirectState
end

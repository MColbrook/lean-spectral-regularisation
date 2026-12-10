module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectProductWork

@[expose] public section

/-! Fixed allocated F producer, with all mutable paper metadata restored.
F is computed from the initial ordinary R_H words and initial node words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirect
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASeedEigenvectorDirectProgram NLASeedEigenvectorDirectSave
  NLASeedEigenvectorDirectState NLASeedEigenvectorDirectMeaning
  NLASeedEigenvectorDirectProduct NLAMatrixMemoryRefinement

def restored (current : MachineState) : MachineState :=
  callResult 4 5 (run restoreAssignments {current with pc:=0})

def returned (current : MachineState) : MachineState :=
  callResult 5 6 (run publishAssignments {restored current with pc:=0})

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=initial.indices 31+4*(initial.indices 0*initial.indices 0)
  output_pointer : final.indices 91060=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  live_frontier : final.indices 91070=initial.indices 31+4*(initial.indices 0*initial.indices 0)
  vandermonde : readMatrix final.memory (initial.indices 31) (initial.indices 0)=
    descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)
  product : readMatrix final.memory (final.indices 91060) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 29) (initial.indices 0)*
      descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)
  memory_frame : ∀ x,x < initial.indices 31 ∨ initial.indices 31+4*(initial.indices 0*initial.indices 0) ≤ x →
    final.memory x=initial.memory x
  high_indices : ∀ i,90000 ≤ i → i < 98000 ∨ 100000 ≤ i → i≠91060 → i≠91070 →
    final.indices i=initial.indices i
  real_frame : ∀ i,12 ≤ i → final.registers i=initial.registers i

theorem returned_memory (current : MachineState) : (returned current).memory=current.memory := by
  change (run publishAssignments {restored current with pc:=0}).memory=current.memory
  rw [run_memory]
  exact run_memory restoreAssignments {current with pc:=0}

theorem returned_reals (current : MachineState) : (returned current).registers=current.registers := by
  change (run publishAssignments {restored current with pc:=0}).registers=current.registers
  rw [run_reals]
  exact run_reals restoreAssignments {current with pc:=0}

theorem returned_result (initial current : MachineState) (h : ProductResult initial current) :
    Result initial (returned current) := by
  have hrCache : Cache initial (restored current) := by
    have hc:=(cache_restore h.cache).pc_transfer initial.pc (address 5)
    simpa only [restored,callResult,relocateState,run_pc_override] using hc
  have hrValues :
      (restored current).indices 0=initial.indices 0 ∧
      (restored current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → (restored current).indices i=initial.indices i) := by
    simpa only [restored,callResult,relocateState,run_pc_override] using restore_values h.cache
  have hpValues:=publish_values hrCache
  have hOutput : (returned current).indices 91060=initial.indices 31+2*(initial.indices 0*initial.indices 0) := hpValues.2.1
  refine ⟨?_,?_,?_,hpValues.1,hpValues.2.1,hpValues.2.2,?_,?_,?_,?_,?_⟩
  · exact (publish_index_frame _ 0 (by omega) (by omega) (by omega)).trans hrValues.1
  · exact (publish_index_frame _ 4500 (by omega) (by omega) (by omega)).trans hrValues.2.1
  · intro i hi hj h31
    exact (publish_index_frame _ i h31 (by omega) (by omega)).trans (hrValues.2.2 i hi hj)
  · rw [returned_memory]
    exact h.vandermonde
  · rw [hOutput,returned_memory]
    exact h.product
  · intro x hx
    rw [returned_memory]
    exact h.memory x hx
  · intro i hi hj hF hfront
    have hRestore : (restored current).indices i=current.indices i :=
      restore_index_frame _ i (by omega) (by omega) (Or.inr (by omega))
    exact (publish_index_frame _ i (by omega) hF hfront).trans (hRestore.trans (h.indices i hi hj))
  · intro i hi
    rw [show (returned current).registers= current.registers from returned_reals current]
    exact h.reals i hi

theorem eigenvectorProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31)
    (hLeft : initial.indices 29+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute eigenvectorProgram ticks initial=some final ∧ Halted eigenvectorProgram final ∧
      final.pc=address 6 ∧ ticks ≤ 200*(initial.indices 0+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,current,he,hpc,hclock,h⟩:=product_execution initial hp hNodes hLeft
  have hrRaw:=program_correct restoreAssignments {current with pc:=0} rfl
  have heRestore : execute eigenvectorProgram 24 current=some (restored current) :=
    execute_call 4 5 (program restoreAssignments) (by decide) rfl current
      (run restoreAssignments {current with pc:=0}) hpc 23 hrRaw.1 hrRaw.2.1
  have hpRaw:=program_correct publishAssignments {restored current with pc:=0} rfl
  have hePublish : execute eigenvectorProgram 4 (restored current)=some (returned current) :=
    execute_call 5 6 (program publishAssignments) (by decide) rfl (restored current)
      (run publishAssignments {restored current with pc:=0}) rfl 3 hpRaw.1 hpRaw.2.1
  have he1:=NLAScalarTrialSelector.execute_trans eigenvectorProgram ticks 24 initial current (restored current) he heRestore
  have heAll:=NLAScalarTrialSelector.execute_trans eigenvectorProgram _ 4 initial (restored current) (returned current) he1 hePublish
  refine ⟨ticks+24+4,returned current,heAll,program_halted _ rfl,rfl,?_,returned_result initial current h⟩
  have hc:=full_clock_bound (initial.indices 0)
  omega

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.dimension,h.bits,h.metadata,h.frontier,h.output_pointer,h.live_frontier,
    h.vandermonde,h.product,h.memory_frame,h.high_indices,h.real_frame⟩

theorem eigenvectorProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31)
    (hLeft : initial.indices 29+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute (embedProgram before eigenvectorProgram after stop) ticks initial=some final ∧
      (embedProgram before eigenvectorProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 6 ∧ ticks ≤ 200*(initial.indices 0+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=eigenvectorProgram_correct {initial with pc:=0} rfl hNodes hLeft
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before eigenvectorProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.dimension,hfinal.bits,hfinal.metadata,hfinal.frontier,hfinal.output_pointer,hfinal.live_frontier,
      hfinal.vandermonde,hfinal.product,hfinal.memory_frame,hfinal.high_indices,hfinal.real_frame⟩⟩

theorem Result.prefix {initial final : MachineState} (h : Result initial final) (x : ℕ)
    (hx : x < initial.indices 31) : final.memory x=initial.memory x :=
  h.memory_frame x (Or.inl hx)

theorem Result.frontier_mono {initial final : MachineState} (h : Result initial final) :
    initial.indices 31 ≤ final.indices 31 := by
  rw [h.frontier]
  omega

end NLASeedEigenvectorDirect
end

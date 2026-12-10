module

public import SpectralRegularisation.Implementation.SeedTriangularJitterGatherWork

@[expose] public section

/-! Fixed allocated second diagonal jitter and actual diagonal eigenvalue buffer.
All mutable paper metadata are restored; the actual step is delta/(8*n). -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterAllocated
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASeedTriangularJitterAllocatedProgram NLASeedTriangularJitterAllocatedSave
  NLASeedTriangularJitterAllocatedState
  NLASeedTriangularJitterCopyShift NLASeedTriangularJitterGather NLAMatrixMemoryRefinement
  NLAComplexSelectionMemory NLARootSeedDiagonalShift

def restored (current : MachineState) : MachineState :=
  callResult 7 8 (run restoreAssignments {current with pc:=0})

def returned (current : MachineState) : MachineState :=
  callResult 8 9 (run publishAssignments {restored current with pc:=0})

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0
  matrix_pointer : final.indices 91080=initial.indices 31
  eigenvalue_pointer : final.indices 91081=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0
  step : final.registers 190=initial.registers 90000/(8*(initial.indices 0:ℝ))
  matrix : readMatrix final.memory (final.indices 91080) (initial.indices 0)=
    shiftedTriangular (readMatrix initial.memory (initial.indices 91065) (initial.indices 0))
      (initial.registers 90000/(8*(initial.indices 0:ℝ)))
  nodes : ∀ j : Fin (initial.indices 0),word final.memory (final.indices 91081) j.val=
    readMatrix final.memory (final.indices 91080) (initial.indices 0) j j
  memory_frame : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ≤ x →
    final.memory x=initial.memory x
  high_indices : ∀ i,90000 ≤ i → i < 100000 ∨ 102000 ≤ i → i≠91080 → i≠91081 →
    final.indices i=initial.indices i
  real_frame : ∀ i,193 ≤ i → final.registers i=initial.registers i

theorem returned_memory (current : MachineState) : (returned current).memory=current.memory := by
  change (run publishAssignments {restored current with pc:=0}).memory=current.memory
  rw [run_memory]
  exact run_memory restoreAssignments {current with pc:=0}

theorem returned_reals (current : MachineState) : (returned current).registers=current.registers := by
  change (run publishAssignments {restored current with pc:=0}).registers=current.registers
  rw [run_reals]
  exact run_reals restoreAssignments {current with pc:=0}

theorem returned_result (initial current : MachineState) (h : GatheredResult initial current) :
    Result initial (returned current) := by
  have hrCache : Cache initial (restored current) := by
    have hc:=(cache_restore h.cache).pc_transfer initial.pc (address 8)
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using hc
  have hrValues :
      (restored current).indices 0=initial.indices 0 ∧
      (restored current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → (restored current).indices i=initial.indices i) := by
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using restore_values h.cache
  have hpValues:=publish_values hrCache
  have hT : (returned current).indices 91080=initial.indices 31 := hpValues.2.1
  have hV : (returned current).indices 91081=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 := hpValues.2.2
  refine ⟨?_,?_,?_,hpValues.1,hT,hV,?_,?_,?_,?_,?_,?_⟩
  · exact (publish_index_frame _ 0 (by omega) (by omega) (by omega)).trans hrValues.1
  · exact (publish_index_frame _ 4500 (by omega) (by omega) (by omega)).trans hrValues.2.1
  · intro i hi hj h31
    exact (publish_index_frame _ i h31 (by omega) (by omega)).trans (hrValues.2.2 i hi hj)
  · exact (congrFun (returned_reals current) 190).trans h.step
  · rw [hT,returned_memory]
    exact h.matrix
  · intro j
    rw [hT,hV,returned_memory,h.matrix]
    exact h.nodes j
  · intro x hx
    rw [returned_memory]
    exact h.memory x hx
  · intro i hi hj hT' hV'
    have hRestore : (restored current).indices i=current.indices i :=
      restore_index_frame _ i (by omega) (by omega) (Or.inr (by omega))
    exact (publish_index_frame _ i (by omega) hT' hV').trans (hRestore.trans (h.indices i hi hj))
  · intro i hi
    rw [show (returned current).registers=current.registers from returned_reals current]
    exact h.reals i hi

theorem clock_quadratic_bound (n : ℕ) : 12*(n*n)+18*n+105 ≤ 200*(n+1)^2 := by nlinarith

theorem triangularJitterProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 0 < initial.indices 0)
    (hspan : initial.indices 91065+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute triangularJitterProgram ticks initial=some final ∧ Halted triangularJitterProgram final ∧
      final.pc=126 ∧ ticks ≤ 200*(initial.indices 0+1)^2 ∧ Result initial final := by
  obtain ⟨shiftTicks,shifted,heShift,hpcShift,hClockShift,hShift⟩:=copy_shift_execution initial hp hn hspan
  obtain ⟨gatherTicks,current,heGather,hpc,hClockGather,h⟩:=gather_execution initial shifted hpcShift hShift
  have he:=NLAScalarTrialSelector.execute_trans triangularJitterProgram shiftTicks gatherTicks
    initial shifted current heShift heGather
  have hrRaw:=program_correct restoreAssignments {current with pc:=0} rfl
  have heRestore : execute triangularJitterProgram 24 current=some (restored current) :=
    execute_call 7 8 (program restoreAssignments) (by decide) rfl current
      (run restoreAssignments {current with pc:=0}) hpc 23 hrRaw.1 hrRaw.2.1
  have hpRaw:=program_correct publishAssignments {restored current with pc:=0} rfl
  have hePublish : execute triangularJitterProgram 4 (restored current)=some (returned current) :=
    execute_call 8 9 (program publishAssignments) (by decide) rfl (restored current)
      (run publishAssignments {restored current with pc:=0}) rfl 3 hpRaw.1 hpRaw.2.1
  have he1:=NLAScalarTrialSelector.execute_trans triangularJitterProgram _ 24 initial current (restored current) he heRestore
  have heAll:=NLAScalarTrialSelector.execute_trans triangularJitterProgram _ 4 initial (restored current) (returned current) he1 hePublish
  refine ⟨shiftTicks+gatherTicks+24+4,returned current,heAll,program_halted _ rfl,halt_address,?_,returned_result initial current h⟩
  have hc:=clock_quadratic_bound (initial.indices 0)
  omega

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.dimension,h.bits,h.metadata,h.frontier,h.matrix_pointer,h.eigenvalue_pointer,h.step,
    h.matrix,h.nodes,h.memory_frame,h.high_indices,h.real_frame⟩

theorem triangularJitterProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length) (hn : 0 < initial.indices 0)
    (hspan : initial.indices 91065+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute (embedProgram before triangularJitterProgram after stop) ticks initial=some final ∧
      (embedProgram before triangularJitterProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+126 ∧ ticks ≤ 200*(initial.indices 0+1)^2 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=triangularJitterProgram_correct {initial with pc:=0} rfl hn hspan
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before triangularJitterProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.dimension,hfinal.bits,hfinal.metadata,hfinal.frontier,hfinal.matrix_pointer,hfinal.eigenvalue_pointer,
      hfinal.step,hfinal.matrix,hfinal.nodes,hfinal.memory_frame,hfinal.high_indices,hfinal.real_frame⟩⟩

theorem Result.prefix {initial final : MachineState} (h : Result initial final) (x : ℕ)
    (hx : x < initial.indices 31) : final.memory x=initial.memory x :=
  h.memory_frame x (Or.inl hx)

theorem Result.frontier_mono {initial final : MachineState} (h : Result initial final) :
    initial.indices 31 ≤ final.indices 31 := by
  rw [h.frontier]
  omega

end NLASeedTriangularJitterAllocated
end

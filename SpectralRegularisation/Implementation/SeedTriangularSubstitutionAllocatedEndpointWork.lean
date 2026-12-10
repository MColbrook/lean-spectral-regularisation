module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedCoreWork

@[expose] public section

/-! Fixed allocated S producer. Metadata are restored before publication. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocated
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionAllocatedProgram NLASeedTriangularSubstitutionAllocatedSave
  NLASeedTriangularSubstitutionAllocatedState NLASeedTriangularSubstitutionAllocatedCore
open scoped BigOperators

def restored (current : MachineState) : MachineState :=
  callResult 3 4 (run restoreAssignments {current with pc:=0})

def returned (current : MachineState) : MachineState :=
  callResult 4 5 (run publishAssignments {restored current with pc:=0})

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4
  basis_pointer : final.indices 91082=initial.indices 31
  lower : ∀ i j : Fin (initial.indices 0),j < i →
    word final.memory (final.indices 91082) (i.val*initial.indices 0+j.val)=0
  diagonal : ∀ i : Fin (initial.indices 0),
    word final.memory (final.indices 91082) (i.val*initial.indices 0+i.val)=1
  recurrence : ∀ i j : Fin (initial.indices 0),i < j →
    (word initial.memory (initial.indices 91081) j.val-
      word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val))*
        word final.memory (final.indices 91082) (i.val*initial.indices 0+j.val)=
      ∑ k : Fin (initial.indices 0),if i < k then
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+k.val)*
          word final.memory (final.indices 91082) (k.val*initial.indices 0+j.val) else 0
  memory_frame : ∀ x,x < initial.indices 31 ∨ initial.indices 31+2*(initial.indices 0*initial.indices 0)+4 ≤ x →
    final.memory x=initial.memory x
  high_indices : ∀ i,90000 ≤ i → i < 100000 ∨ 102000 ≤ i → i≠91082 → final.indices i=initial.indices i
  real_frame : ∀ i,26 ≤ i → final.registers i=initial.registers i

theorem returned_memory (current : MachineState) : (returned current).memory=current.memory := by
  change (run publishAssignments {restored current with pc:=0}).memory=current.memory
  rw [run_memory]
  exact run_memory restoreAssignments {current with pc:=0}

theorem returned_reals (current : MachineState) : (returned current).registers=current.registers := by
  change (run publishAssignments {restored current with pc:=0}).registers=current.registers
  rw [run_reals]
  exact run_reals restoreAssignments {current with pc:=0}

theorem returned_result (initial current : MachineState) (h : CoreResult initial current) :
    Result initial (returned current) := by
  have hrCache : Cache initial (restored current) := by
    have hc:=(cache_restore h.cache).pc_transfer initial.pc (address 4)
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using hc
  have hrValues :
      (restored current).indices 0=initial.indices 0 ∧
      (restored current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → (restored current).indices i=initial.indices i) := by
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using restore_values h.cache
  have hpValues:=publish_values hrCache
  have hS : (returned current).indices 91082=initial.indices 31 := hpValues.2
  refine ⟨?_,?_,?_,hpValues.1,hS,?_,?_,?_,?_,?_,?_⟩
  · exact (publish_index_frame _ 0 (by omega) (by omega)).trans hrValues.1
  · exact (publish_index_frame _ 4500 (by omega) (by omega)).trans hrValues.2.1
  · intro i hi hj h31
    exact (publish_index_frame _ i h31 (by omega)).trans (hrValues.2.2 i hi hj)
  · rw [hS,returned_memory]
    exact h.lower
  · rw [hS,returned_memory]
    exact h.diagonal
  · rw [hS,returned_memory]
    exact h.recurrence
  · intro x hx
    rw [returned_memory]
    exact h.memory x hx
  · intro i hi hj hS'
    have hRestore : (restored current).indices i=current.indices i :=
      restore_index_frame _ i (by omega) (by omega) (Or.inr (by omega))
    exact (publish_index_frame _ i (by omega) hS').trans (hRestore.trans (h.indices i hi hj))
  · intro i hi
    rw [show (returned current).registers=current.registers from returned_reals current]
    exact h.reals i hi

theorem cubic_clock (n : ℕ) : 200*(n+1)^3+71 ≤ 300*(n+1)^3 := by
  ring_nf
  omega

theorem allocatedProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ ticks final,execute allocatedProgram ticks initial=some final ∧ Halted allocatedProgram final ∧
      final.pc=209 ∧ ticks ≤ 300*(initial.indices 0+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,current,he,hpc,hClock,h⟩:=core_execution initial hp hT hV hDiv
  have hrRaw:=program_correct restoreAssignments {current with pc:=0} rfl
  have heRestore : execute allocatedProgram 24 current=some (restored current) :=
    execute_call 3 4 (program restoreAssignments) (by decide) rfl current
      (run restoreAssignments {current with pc:=0}) hpc 23 hrRaw.1 hrRaw.2.1
  have hpRaw:=program_correct publishAssignments {restored current with pc:=0} rfl
  have hePublish : execute allocatedProgram 3 (restored current)=some (returned current) :=
    execute_call 4 5 (program publishAssignments) (by decide) rfl (restored current)
      (run publishAssignments {restored current with pc:=0}) rfl 2 hpRaw.1 hpRaw.2.1
  have he1:=NLAScalarTrialSelector.execute_trans allocatedProgram ticks 24 initial current (restored current) he heRestore
  have heAll:=NLAScalarTrialSelector.execute_trans allocatedProgram _ 3 initial (restored current) (returned current) he1 hePublish
  refine ⟨ticks+24+3,returned current,heAll,program_halted _ rfl,halt_address,?_,returned_result initial current h⟩
  have hc:=cubic_clock (initial.indices 0)
  omega

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.dimension,h.bits,h.metadata,h.frontier,h.basis_pointer,h.lower,h.diagonal,h.recurrence,h.memory_frame,h.high_indices,h.real_frame⟩

theorem allocatedProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ ticks final,execute (embedProgram before allocatedProgram after stop) ticks initial=some final ∧
      (embedProgram before allocatedProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+209 ∧ ticks ≤ 300*(initial.indices 0+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=allocatedProgram_correct {initial with pc:=0} rfl hT hV hDiv
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before allocatedProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.dimension,hfinal.bits,hfinal.metadata,hfinal.frontier,hfinal.basis_pointer,hfinal.lower,
      hfinal.diagonal,hfinal.recurrence,hfinal.memory_frame,hfinal.high_indices,hfinal.real_frame⟩⟩

theorem Result.prefix {initial final : MachineState} (h : Result initial final) (x : ℕ)
    (hx : x < initial.indices 31) : final.memory x=initial.memory x :=
  h.memory_frame x (Or.inl hx)

theorem Result.frontier_mono {initial final : MachineState} (h : Result initial final) :
    initial.indices 31 ≤ final.indices 31 := by rw [h.frontier];omega

theorem Result.basis_span {initial final : MachineState} (h : Result initial final) :
    final.indices 91082+2*(final.indices 0*final.indices 0) ≤ final.indices 31 := by
  rw [h.basis_pointer,h.dimension,h.frontier]
  omega

end NLASeedTriangularSubstitutionAllocated
end

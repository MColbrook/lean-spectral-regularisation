module

public import SpectralRegularisation.Implementation.SeedTriangularInverseCoreWork
public import SpectralRegularisation.Implementation.SeedTriangularInverseClockWork

@[expose] public section

/-! Actual allocated inverse of the stored substitution basis. The wrapper
preserves earlier buffers and metadata, and a final existential theorem
chooses all code and scheme constants before every runtime input. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverse
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLASeedTriangularInverseProgram NLASeedTriangularInverseSave NLASeedTriangularInverseState
  NLASeedTriangularInverseCore

def restored (kernel : Program) (current : MachineState) : MachineState :=
  callResult kernel 3 4 (run restoreAssignments {current with pc:=0})

def returned (kernel : Program) (current : MachineState) : MachineState :=
  callResult kernel 4 5 (run publishAssignments {restored kernel current with pc:=0})

structure Result (q R : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  frontier : final.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+
    NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2
  inverse_pointer : final.indices 91083=initial.indices 31
  left_inverse : readMatrix final.memory (final.indices 91083) (initial.indices 0)*
    readMatrix initial.memory (initial.indices 91082) (initial.indices 0)=1
  right_inverse : readMatrix initial.memory (initial.indices 91082) (initial.indices 0)*
    readMatrix final.memory (final.indices 91083) (initial.indices 0)=1
  memory_frame : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+2*(initial.indices 0*initial.indices 0)+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 ≤ x →
    final.memory x=initial.memory x
  high_indices : ∀ i,90000 ≤ i → i < 100000 ∨ 101000 ≤ i →
    i≠91083 → final.indices i=initial.indices i
  real_frame : ∀ i,9 ≤ i → final.registers i=initial.registers i

theorem returned_memory (kernel : Program) (current : MachineState) :
    (returned kernel current).memory=current.memory := by
  change (run publishAssignments {restored kernel current with pc:=0}).memory=current.memory
  rw [run_memory]
  exact run_memory restoreAssignments {current with pc:=0}

theorem returned_reals (kernel : Program) (current : MachineState) :
    (returned kernel current).registers=current.registers := by
  change (run publishAssignments {restored kernel current with pc:=0}).registers=current.registers
  rw [run_reals]
  exact run_reals restoreAssignments {current with pc:=0}

theorem returned_result (q R : ℕ) (kernel : Program) (initial current : MachineState)
    (h : CoreResult q R initial current) : Result q R initial (returned kernel current) := by
  have hrCache : Cache q R initial (restored kernel current) := by
    have hc:=(cache_restore h.cache).pc_transfer initial.pc (address kernel 4)
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using hc
  have hrValues :
      (restored kernel current).indices 0=initial.indices 0 ∧
      (restored kernel current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → (restored kernel current).indices i=initial.indices i) := by
    simpa only [restored,callResult,relocateState,NLASeedEigenvectorDirectState.run_pc_override] using restore_values h.cache
  have hpValues:=publish_values hrCache
  have hV : (returned kernel current).indices 91083=initial.indices 31 := hpValues.2
  refine ⟨?_,?_,?_,hpValues.1,hV,?_,?_,?_,?_,?_⟩
  · exact (publish_index_frame _ 0 (by omega) (by omega)).trans hrValues.1
  · exact (publish_index_frame _ 4500 (by omega) (by omega)).trans hrValues.2.1
  · intro i hi hj h31
    exact (publish_index_frame _ i h31 (by omega)).trans (hrValues.2.2 i hi hj)
  · rw [hV,returned_memory]
    exact h.left_inverse
  · rw [hV,returned_memory]
    exact h.right_inverse
  · intro x hx
    rw [returned_memory]
    exact h.memory x hx
  · intro i hi hj hV'
    have hRestore : (restored kernel current).indices i=current.indices i :=
      restore_index_frame _ i (by omega) (by omega) (Or.inr (by omega))
    exact (publish_index_frame _ i (by omega) hV').trans
      (hRestore.trans (h.indices i (by omega) hj))
  · intro i hi
    rw [show (returned kernel current).registers=current.registers from returned_reals kernel current]
    exact h.reals i hi

theorem inverseProgram_correct (q R : ℕ) (kernel : Program) (C : ℝ)
    (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hSpan : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hUnit : IsUnit (readMatrix initial.memory (initial.indices 91082) (initial.indices 0))) :
    ∃ ticks final,execute (inverseProgram q R kernel) ticks initial=some final ∧
      Halted (inverseProgram q R kernel) final ∧ final.pc=kernel.length+70 ∧
      (ticks:ℝ) ≤ (C+71)*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨ticks,inverseTicks,current,he,hpc,hTicks,hClock,h⟩:=
    backend_execution q R kernel C hq hBackend initial hp hn hSpan hUnit
  have hrRaw:=program_correct restoreAssignments {current with pc:=0} rfl
  have heRestore : execute (inverseProgram q R kernel) 24 current=some (restored kernel current) :=
    execute_call q R kernel 3 4 (program restoreAssignments) (by decide) rfl current
      (run restoreAssignments {current with pc:=0}) hpc 23 hrRaw.1 hrRaw.2.1
  have hpRaw:=program_correct publishAssignments {restored kernel current with pc:=0} rfl
  have hePublish : execute (inverseProgram q R kernel) 3 (restored kernel current)=some (returned kernel current) :=
    execute_call q R kernel 4 5 (program publishAssignments) (by decide) rfl (restored kernel current)
      (run publishAssignments {restored kernel current with pc:=0}) rfl 2 hpRaw.1 hpRaw.2.1
  have he1:=NLAScalarTrialSelector.execute_trans (inverseProgram q R kernel) ticks 24 initial current
    (restored kernel current) he heRestore
  have heAll:=NLAScalarTrialSelector.execute_trans (inverseProgram q R kernel) _ 3 initial
    (restored kernel current) (returned kernel current) he1 hePublish
  refine ⟨ticks+24+3,returned kernel current,heAll,program_halted q R kernel _ rfl,halt_address kernel,?_,
    returned_result q R kernel initial current h⟩
  have hc:=NLASeedTriangularInverseClock.allocator_clock (initial.indices 0) inverseTicks C hn hC hClock
  have ht : ticks+24+3=inverseTicks+71 := by omega
  rw [ht]
  exact hc

theorem Result.pc_transfer {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (inputPC outputPC : ℕ) : Result q R {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.dimension,h.bits,h.metadata,h.frontier,h.inverse_pointer,h.left_inverse,h.right_inverse,
    h.memory_frame,h.high_indices,h.real_frame⟩

theorem inverseProgram_in_caller (q R : ℕ) (kernel : Program) (C : ℝ)
    (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (before after : Program) (stop : Instruction) (initial : MachineState) (hp : initial.pc=before.length)
    (hn : 2 ≤ initial.indices 0)
    (hSpan : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hUnit : IsUnit (readMatrix initial.memory (initial.indices 91082) (initial.indices 0))) :
    ∃ ticks final,execute (embedProgram before (inverseProgram q R kernel) after stop) ticks initial=some final ∧
      (embedProgram before (inverseProgram q R kernel) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+(kernel.length+70) ∧
      (ticks:ℝ) ≤ (C+71)*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=
    inverseProgram_correct q R kernel C hq hC hBackend {initial with pc:=0} rfl hn hSpan hUnit
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before (inverseProgram q R kernel) after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.dimension,hfinal.bits,hfinal.metadata,hfinal.frontier,hfinal.inverse_pointer,hfinal.left_inverse,
      hfinal.right_inverse,hfinal.memory_frame,hfinal.high_indices,hfinal.real_frame⟩⟩

theorem exists_fixed_allocated_inverse :
    ∃ (q R : ℕ) (C : ℝ) (kernel p : Program),2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      p=inverseProgram q R kernel ∧
      ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
        initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        IsUnit (readMatrix initial.memory (initial.indices 91082) (initial.indices 0)) →
        ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
          final.pc=kernel.length+70 ∧ (ticks:ℝ) ≤ C*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨q,R,C,kernel,hq,hRank,hC,hBackend,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+71,kernel,inverseProgram q R kernel,hq,hRank,by linarith,rfl,?_⟩
  intro initial hp hn hSpan hUnit
  exact inverseProgram_correct q R kernel C hq hC.le hBackend initial hp hn hSpan hUnit

theorem Result.prefix {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (x : ℕ) (hx : x < initial.indices 31) : final.memory x=initial.memory x :=
  h.memory_frame x (Or.inl hx)

theorem Result.frontier_mono {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    initial.indices 31 ≤ final.indices 31 := by rw [h.frontier];omega

theorem Result.inverse_span {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 91083+2*(final.indices 0*final.indices 0) ≤ final.indices 31 := by
  rw [h.inverse_pointer,h.dimension,h.frontier]
  omega

end NLASeedTriangularInverse
end

module

public import SpectralRegularisation.Implementation.ComplexSortShiftAllocatedProgramWork

@[expose] public section

/-! Unconditional allocated sort-and-jitter execution from the actual node
pointer and live frontier. No new array, ordering, or shifted table is input. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftAllocated
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAComplexSelectionMemory NLAComplexSortShiftAllocatedProgram

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  nodes : final.indices 91051=initial.indices 31+2*initial.indices 0
  frontier : final.indices 31=initial.indices 31+4*initial.indices 0
  count : final.indices 96000=initial.indices 0
  sorted_pointer : final.indices 96002=initial.indices 31
  shifted_pointer : final.indices 96003=initial.indices 31+2*initial.indices 0
  metadata : ∀ i,7 ≤ i → i < 96000 → i≠31 → i≠91051 → final.indices i=initial.indices i
  high_indices : ∀ i,98000 ≤ i → final.indices i=initial.indices i
  step : final.registers 190=initial.registers 190
  real_frame : ∀ i,195 ≤ i → final.registers i=initial.registers i
  input_words : ∀ j < initial.indices 0,word final.memory (initial.indices 91051) j=
    word initial.memory (initial.indices 91051) j
  permutation : ∃ σ : Equiv.Perm (Fin (initial.indices 0)),
    ∀ j : Fin (initial.indices 0),word final.memory (initial.indices 31) j=
      word initial.memory (initial.indices 91051) (σ j)
  ordered : Monotone (fun j : Fin (initial.indices 0)=>
    (word final.memory (initial.indices 31) j).re)
  shifted_words : ∀ j < initial.indices 0,word final.memory (initial.indices 31+2*initial.indices 0) j=
    word final.memory (initial.indices 31) j+Complex.ofReal ((j:ℝ)*initial.registers 190)
  memory_frame : ∀ x,x < initial.indices 31 ∨ initial.indices 31+4*initial.indices 0 ≤ x →
    final.memory x=initial.memory x

theorem returned_result (initial core : MachineState)
    (h : NLAComplexSortShift.Result (run setupAssignments initial) core) :
    Result initial (returned core) := by
  obtain ⟨h0,h31,hn,hsrc,hbase,hout,hz,hfront⟩:=setup_values initial
  have hc (i : ℕ) (hl : 7 ≤ i) (hh : i < 96900) :
      core.indices i=(run setupAssignments initial).indices i := h.metadata i hl hh
  have cz : core.indices 96800=0 := (hc _ (by omega) (by omega)).trans hz
  have cf : core.indices 96803=initial.indices 31+4*initial.indices 0 :=
    (hc _ (by omega) (by omega)).trans hfront
  have cn : core.indices 96000=initial.indices 0 := (hc _ (by omega) (by omega)).trans hn
  have cb : core.indices 96002=initial.indices 31 := (hc _ (by omega) (by omega)).trans hbase
  have co : core.indices 96003=initial.indices 31+2*initial.indices 0 :=
    (hc _ (by omega) (by omega)).trans hout
  have hr := run_reals setupAssignments initial
  have hm := run_memory setupAssignments initial
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [returned] using h.dimension.trans h0
  · simp [returned,co,cz]
  · simp [returned,cf,cz]
  · simp [returned,cn]
  · simp [returned,cb]
  · simp [returned,co]
  · intro i hi hh h31' hnode
    have hp:=setup_index_frame initial i (by simp;omega)
    simp [returned,Function.update_of_ne h31',Function.update_of_ne hnode,
      hc i hi (by omega),hp]
  · intro i hi
    have hp:=setup_index_frame initial i (by simp;omega)
    simp [returned,Function.update_of_ne (by omega : i≠31),
      Function.update_of_ne (by omega : i≠91051),h.high_indices i hi,hp]
  · exact h.step.trans (congrFun hr 190)
  · intro i hi
    exact (h.real_frame i hi).trans (congrFun hr i)
  · intro j hj
    have hw:=h.input_words j (by rw [hn];exact hj)
    rw [hsrc,hm] at hw
    exact hw
  · have hp:=h.permutation
    rw [hn,hbase,hsrc,hm] at hp
    exact hp
  · have ho:=h.ordered
    rw [hn,hbase] at ho
    exact ho
  · intro j hj
    have hw:=h.shifted_words j (by rw [hn];exact hj)
    rw [hout,hbase,congrFun hr 190] at hw
    exact hw
  · intro x hx
    have hs : x < (run setupAssignments initial).indices 96002 ∨
        (run setupAssignments initial).indices 96002+2*(run setupAssignments initial).indices 96000 ≤ x := by
      rw [hbase,hn]
      rcases hx with hh|hh <;> omega
    have ht : x < (run setupAssignments initial).indices 96003 ∨
        (run setupAssignments initial).indices 96003+2*(run setupAssignments initial).indices 96000 ≤ x := by
      rw [hout,hn]
      rcases hx with hh|hh <;> omega
    have hh:=h.memory_frame x hs ht
    rw [hm] at hh
    exact hh

theorem allocatedProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hbefore : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute allocatedProgram ticks initial=some final ∧ Halted allocatedProgram final ∧
      final.pc=83 ∧ ticks ≤ 8*(initial.indices 0)^2+44*initial.indices 0+41 ∧ Result initial final := by
  obtain ⟨h0,h31,hn,hsrc,hbase,hout,hz,hfront⟩:=setup_values initial
  have he0:=setup_execute initial hp
  have hpc : (run setupAssignments initial).pc=before.length := by
    rw [run_pc,hp,before_length]
    rfl
  obtain ⟨ticks,core,he,htarget,hcorepc,hclock,hcore⟩:=
    NLAComplexSortShift.fullProgram_in_caller before after (.indexAdd 91051 96003 96800 82)
      (run setupAssignments initial) hpc
      (by rw [hsrc,hn,hbase];exact Or.inl hbefore)
      (by rw [hsrc,hn,hout];exact Or.inl (by omega))
      (by rw [hbase,hn,hout];exact Or.inl le_rfl)
  change execute allocatedProgram ticks (run setupAssignments initial)=some core at he
  have hc81 : core.pc=81 := by rw [before_length] at hcorepc;exact hcorepc
  have her:=returned_execute core hc81
  have he1:=NLAScalarTrialSelector.execute_trans allocatedProgram 8 ticks initial
    (run setupAssignments initial) core he0 he
  have heAll:=NLAScalarTrialSelector.execute_trans allocatedProgram _ 2 initial core (returned core) he1 her
  refine ⟨8+ticks+2,returned core,heAll,returned_halted core,rfl,?_,returned_result initial core hcore⟩
  rw [hn] at hclock
  omega

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.dimension,h.nodes,h.frontier,h.count,h.sorted_pointer,h.shifted_pointer,h.metadata,h.high_indices,
    h.step,h.real_frame,h.input_words,h.permutation,h.ordered,h.shifted_words,h.memory_frame⟩

theorem allocatedProgram_in_caller (beforeProgram afterProgram : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=beforeProgram.length)
    (hbefore : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute (embedProgram beforeProgram allocatedProgram afterProgram stop) ticks initial=some final ∧
      (embedProgram beforeProgram allocatedProgram afterProgram stop)[final.pc]?=some stop ∧
      final.pc=beforeProgram.length+83 ∧
      ticks ≤ 8*(initial.indices 0)^2+44*initial.indices 0+41 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=allocatedProgram_correct {initial with pc:=0} rfl hbefore
  have hstart : relocateState beforeProgram.length {initial with pc:=0}=initial := by
    change {initial with pc:=beforeProgram.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute beforeProgram allocatedProgram afterProgram stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState beforeProgram.length result,hembed,
    embedProgram_halt_target beforeProgram _ afterProgram stop result hh,congrArg (beforeProgram.length+·) hpc,
    hclock,⟨hfinal.dimension,hfinal.nodes,hfinal.frontier,hfinal.count,hfinal.sorted_pointer,hfinal.shifted_pointer,
      hfinal.metadata,hfinal.high_indices,hfinal.step,hfinal.real_frame,hfinal.input_words,
      hfinal.permutation,hfinal.ordered,hfinal.shifted_words,hfinal.memory_frame⟩⟩

theorem Result.prefix {initial final : MachineState} (h : Result initial final) (x : ℕ)
    (hx : x < initial.indices 31) : final.memory x=initial.memory x :=
  h.memory_frame x (Or.inl hx)

theorem Result.frontier_mono {initial final : MachineState} (h : Result initial final) :
    initial.indices 31 ≤ final.indices 31 := by
  rw [h.frontier]
  omega

end NLAComplexSortShiftAllocated
end

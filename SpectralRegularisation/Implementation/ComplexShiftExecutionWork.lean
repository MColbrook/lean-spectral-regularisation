module

public import SpectralRegularisation.Implementation.ComplexShiftStateWork

@[expose] public section

/-! Complete actual jitter loop with exact arithmetic, output words and frames.
Only separation of the two ordinary complex spans is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexShiftExecution
open DeterministicSpectralRegularisation NLAComplexShiftProgram
  NLAComplexSelectionMemory NLAComplexShiftState

structure Invariant (initial s : MachineState) (j : ℕ) : Prop where
  pc : s.pc=7
  count : s.indices 96000=initial.indices 96000
  source : s.indices 96002=initial.indices 96002
  destination : s.indices 96003=initial.indices 96003
  counter : s.indices 97000=j
  one : s.indices 97004=1
  two : s.indices 97005=2
  source_pointer : s.indices 97001=initial.indices 96002+2*j
  destination_pointer : s.indices 97002=initial.indices 96003+2*j
  accumulator : s.registers 192=(j:ℝ)*initial.registers 190
  step : s.registers 190=initial.registers 190
  words : ∀ i < j,word s.memory (initial.indices 96003) i=
    word initial.memory (initial.indices 96002) i+Complex.ofReal ((i:ℝ)*initial.registers 190)
  memory_frame : ∀ x,x < initial.indices 96003 ∨
    initial.indices 96003+2*j ≤ x → s.memory x=initial.memory x
  index_frame : IndexFrame initial s
  real_frame : RealFrame initial s

theorem Invariant.pc_reset {initial s : MachineState} {j : ℕ}
    (h : Invariant initial s j) : Invariant initial {s with pc:=7} j := by
  exact ⟨rfl,h.count,h.source,h.destination,h.counter,h.one,h.two,
    h.source_pointer,h.destination_pointer,h.accumulator,h.step,h.words,
    h.memory_frame,h.index_frame,h.real_frame⟩

theorem initial_invariant (initial : MachineState) : Invariant initial (ready initial) 0 := by
  obtain ⟨hp,hi,hsp,hdp,ho,ht,ha,hm⟩:=ready_values initial
  refine ⟨hp,(ready_frames initial).1 _ (by omega),(ready_frames initial).1 _ (by omega),
    (ready_frames initial).1 _ (by omega),hi,ho,ht,?_,?_,?_,
    (ready_frames initial).2 _ (by omega),?_,?_,(ready_frames initial).1,(ready_frames initial).2⟩
  · simpa using hsp
  · simpa using hdp
  · simpa using ha
  · intro i hi
    omega
  · intro x hx
    exact congrFun hm x

theorem next_invariant {initial s : MachineState} {j : ℕ}
    (h : Invariant initial s j) (hj : j < initial.indices 96000)
    (hsep : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    Invariant initial (bodyResult s) (j+1) := by
  obtain ⟨hp,hi,hsp,hdp,ho,ht,ha,hs⟩:=body_values s
  have hRead : word s.memory (initial.indices 96002) j=
      word initial.memory (initial.indices 96002) j := by
    apply Complex.ext
    · exact h.memory_frame _ (by rcases hsep with hh|hh <;> omega)
    · exact h.memory_frame _ (by rcases hsep with hh|hh <;> omega)
  have hm:=body_memory_at s (initial.indices 96002) (initial.indices 96003) j
    h.source_pointer h.destination_pointer
  refine ⟨hp,((body_frames s).1 _ (by omega)).trans h.count,
    ((body_frames s).1 _ (by omega)).trans h.source,
    ((body_frames s).1 _ (by omega)).trans h.destination,?_,ho.trans h.one,ht.trans h.two,
    ?_,?_,?_,hs.trans h.step,?_,?_,h.index_frame.trans (body_frames s).1,
    h.real_frame.trans (body_frames s).2⟩
  · rw [hi,h.counter]
  · rw [hsp,h.source_pointer]
    omega
  · rw [hdp,h.destination_pointer]
    omega
  · rw [ha,h.accumulator,h.step,Nat.cast_add,Nat.cast_one]
    ring
  · intro i hi
    by_cases hij : i < j
    · rw [hm,putWord_other _ _ _ _ _ (by omega)]
      exact h.words i hij
    · have he : i=j := by omega
      subst i
      rw [hm,putWord_same,hRead,h.accumulator]
  · intro x hx
    have ho : x < s.indices 97002 ∨ s.indices 97002+2 ≤ x := by
      rw [h.destination_pointer]
      rcases hx with hh|hh <;> omega
    have hpast : x < initial.indices 96003 ∨ initial.indices 96003+2*j ≤ x := by
      rcases hx with hh|hh <;> omega
    exact (body_memory_outside s x ho).trans (h.memory_frame x hpast)

theorem shift_loop (initial : MachineState)
    (hsep : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∀ remaining j (s : MachineState),j+remaining=initial.indices 96000 →
      Invariant initial s j →
      ∃ final,execute shiftProgram (12*remaining+1) s=some final ∧ Halted shiftProgram final ∧
        final.pc=19 ∧ Invariant initial {final with pc:=7} (initial.indices 96000) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j s hsum h
    have hj : j=initial.indices 96000 := by omega
    have hg : ¬s.indices 97000 < s.indices 96000 := by rw [h.counter,h.count];omega
    refine ⟨{s with pc:=19},finish_execute s h.pc hg,shift_halted _ rfl,rfl,?_⟩
    simpa only [hj] using h.pc_reset
  | succ remaining ih =>
    intro j s hsum h
    have hg : s.indices 97000 < s.indices 96000 := by rw [h.counter,h.count];omega
    have he:=body_execute s h.pc h.one h.two hg
    obtain ⟨final,hr,hh,hpc,hfinal⟩:=ih (j+1) (bodyResult s) (by omega)
      (next_invariant h (by omega) hsep)
    refine ⟨final,?_,hh,hpc,hfinal⟩
    have hc : 12*(remaining+1)+1=12+(12*remaining+1) := by omega
    rw [hc]
    exact NLAScalarTrialSelector.execute_trans shiftProgram _ _ s (bodyResult s) final he hr

structure Result (initial final : MachineState) : Prop where
  words : ∀ j < initial.indices 96000,word final.memory (initial.indices 96003) j=
    word initial.memory (initial.indices 96002) j+Complex.ofReal ((j:ℝ)*initial.registers 190)
  memory_frame : ∀ x,x < initial.indices 96003 ∨
    initial.indices 96003+2*initial.indices 96000 ≤ x → final.memory x=initial.memory x
  index_frame : IndexFrame initial final
  real_frame : RealFrame initial final

theorem shiftProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hsep : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∃ final,execute shiftProgram (12*initial.indices 96000+8) initial=some final ∧
      Halted shiftProgram final ∧ final.pc=19 ∧ Result initial final := by
  have he:=setup_execute initial hp
  obtain ⟨final,hr,hh,hpc,hfinal⟩:=shift_loop initial hsep (initial.indices 96000) 0 (ready initial)
    (by omega) (initial_invariant initial)
  refine ⟨final,?_,hh,hpc,⟨hfinal.words,hfinal.memory_frame,hfinal.index_frame,hfinal.real_frame⟩⟩
  rw [show 12*initial.indices 96000+8=7+(12*initial.indices 96000+1) by omega]
  exact NLAScalarTrialSelector.execute_trans shiftProgram _ _ initial (ready initial) final he hr

theorem shiftProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hsep : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∃ final,execute (embedProgram before shiftProgram after stop)
      (12*initial.indices 96000+8) initial=some final ∧
      (embedProgram before shiftProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+19 ∧ Result initial final := by
  obtain ⟨result,he,hh,hpc,hfinal⟩:=shiftProgram_correct {initial with pc:=0} rfl hsep
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before shiftProgram after stop
    (12*initial.indices 96000+8) {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,
    ⟨hfinal.words,hfinal.memory_frame,hfinal.index_frame,hfinal.real_frame⟩⟩

end NLAComplexShiftExecution
end
